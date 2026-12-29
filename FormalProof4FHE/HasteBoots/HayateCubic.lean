module
public import FormalProof4FHE.HasteBoots.HayateLookup
public import FormalProof4FHE.HasteBoots.HayateScript

@[expose] public section
/-!
# Cubic sumcheck for a bank of weighted products

The prover sends four coefficients at each step. The verifier folds
the equality weights and both rows in the analysis with the same
challenge. Only the current coefficients and the previous draws are
needed to define a local exceptional set. All rows of a candidate are
tested together, even if the candidate is chosen later.
-/
namespace FormalProof4FHE.HasteBoots.HayateCubic

open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateCandidates.Book (unionRisk union_count)
open HayateScript HayateChecks
open WhirSharedSumcheck (fold folds pair)
open WhirAuxLinear (poly combine)
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

/-- Indices for candidate source vectors. -/
structure Pool (I : Type) where
  list : Finset I
  bound : list.card ≤ 2^35

variable {I : Type} {log : Log} {d k j : ℕ}

namespace Pool

variable (p : Pool I) (bad : I → K → Prop)
  (cost : ∀ i ∈ p.list, (univ.filter (bad i)).card ≤ 2^53)

theorem cap (cost : ∀ i ∈ p.list, (univ.filter (bad i)).card ≤ 2^53) : (univ.filter (unionRisk p.list bad)).card ≤ 2^88 :=
  (union_count _ bad _ cost).trans ((Nat.mul_le_mul_right _ p.bound).trans (by decide))

def ask (price : ∀ i ∈ p.list, (univ.filter (bad i)).card ≤ 2^53) : Script K [false] :=
  (Script.small _ (p.cap bad price)).map HayateQuantumFold.scalar

theorem clean {z : K} (safe : Safe log) (run : Runs log (p.ask bad cost) z)
    {i : I} (hi : i ∈ p.list) : ¬ bad i z := by
  obtain ⟨raw,h,rfl⟩ := run.map
  exact fun hbad => safe.scalar h.small ⟨i,hi,hbad⟩

end Pool

abbrev Message := Fin 4 → K
abbrev Msgs (d : ℕ) := Fin d → Message
abbrev Point (d : ℕ) := Fin d → K

def sum01 (m : Message) := combine m 0 + combine m 1

theorem horner (m : Message) (x : K) :
    combine m x = m 0 + x*(m 1 + x*(m 2 + x*m 3)) := by
  simp only [combine,Fin.sum_univ_four]
  simp
  ring

theorem boolean (m : Message) : sum01 m = m 0 + m 0 + m 1 + m 2 + m 3 := by
  rw [sum01,horner,horner]
  ring

structure Bank (j : ℕ) where
  coeff : Fin j → K
  weight : Row
  left : Fin j → Row
  right : Fin j → Row

namespace Bank

variable (s : Bank j)

def advance (x : K) : Bank j :=
  ⟨s.coeff,fold s.weight x,fun i => fold (s.left i) x,fun i => fold (s.right i) x⟩

def restrict (xs : List K) : Bank j :=
  ⟨s.coeff,folds xs s.weight,fun i => folds xs (s.left i),fun i => folds xs (s.right i)⟩

theorem restrict_cons (a : K) (xs : List K) :
    s.restrict (a :: xs) = (s.advance a).restrict xs := rfl

def total (n : ℕ) :=
  ∑ i, s.coeff i * ∑ l ∈ range (2^n), s.weight l * (s.left i l * s.right i l)

def line (a : Row) (l : ℕ) : K[X] :=
  C (a (2*l)) + X * C (a (2*l+1) - a (2*l))

theorem affine (a : Row) (l : ℕ) : (line a l).natDegree ≤ 1 := by
  unfold line
  exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

def honest (d : ℕ) : K[X] :=
  ∑ i, C (s.coeff i) * ∑ l ∈ range (2^d), line s.weight l *
    (line (s.left i) l * line (s.right i) l)

theorem cubic (n : ℕ) : (s.honest n).natDegree ≤ 3 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  apply natDegree_sum_le_of_forall_le
  intro l _
  exact natDegree_mul_le.trans (Nat.add_le_add (affine _ _)
    (natDegree_mul_le.trans (Nat.add_le_add (affine _ _) (affine _ _))))

theorem at_point (n : ℕ) (x : K) :
    (s.honest n).eval x = (s.advance x).total n := by
  simp only [honest,line,eval_finsetSum,eval_add,eval_mul,eval_X,eval_C,total,advance,WhirSharedSumcheck.fold]

theorem endpoints (n : ℕ) :
    (s.honest n).eval 0 + (s.honest n).eval 1 = s.total (n+1) := by
  rw [at_point,at_point]
  simp only [advance,total,← sum_add_distrib,← mul_add,pow_succ',pair]
  simp [WhirSharedSumcheck.fold]

def bad (n : ℕ) (m : Message) (x : K) :=
  s.honest n ≠ poly m ∧ (s.advance x).total n = combine m x

theorem discrepancy {F : Type} [Field F] [Fintype F]
    (a b : F[X]) {n : ℕ} (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (event : F → Prop) (why : ∀ z, event z → a ≠ b ∧ a.eval z = b.eval z) :
    (univ.filter event).card ≤ n := by
  refine (card_le_degree_of_subset_roots (p := a-b) ?_).trans
    ((natDegree_sub_le _ _).trans (max_le ha hb))
  intro z hz
  obtain ⟨ne,h⟩ := why z (mem_filter.mp hz).2
  exact (mem_roots (sub_ne_zero.mpr ne)).mpr (by rw [IsRoot,eval_sub,sub_eq_zero]; exact h)

theorem bad_count (n : ℕ) (m : Message) : (univ.filter (s.bad n m)).card ≤ 3 := by
  apply discrepancy (s.honest n) (poly m) (s.cubic _) (WhirAuxLinear.degree _)
  intro x hx
  rw [at_point,WhirAuxLinear.evaluate]
  exact hx

theorem previous {x : K} {n : ℕ} {m : Message}
    (safe : ¬ s.bad n m x) (next : (s.advance x).total n = combine m x) :
    s.total (n+1) = sum01 m := by
  have eq : s.honest n = poly m := by_contra fun ne => safe ⟨ne,next⟩
  rw [← endpoints,eq,WhirAuxLinear.evaluate,WhirAuxLinear.evaluate]
  rfl

end Bank

/-- Check the recurrence and prescribed last value as in the unmasked verifier. -/
def checks : (d : ℕ) → Msgs d → Point d → K → K → Prop
  | 0, _, _, start, last => start = last
  | n+1, m, x, start, last => sum01 (m 0) = start ∧
      checks n (Fin.tail m) (Fin.tail x) (combine (m 0) (x 0)) last

variable (p : Pool I)

def draw : (d : ℕ) → Msgs d → (I → Bank j) → Script (Point d) (List.replicate d false)
  | 0, _, _ => .done Fin.elim0
  | n+1, m, s =>
    (p.ask (fun i => (s i).bad n (m 0)) (fun i _ =>
      ((s i).bad_count _ _).trans (by decide))).bind fun x =>
      (draw n (Fin.tail m) (fun i => (s i).advance x)).map (fun xs => Fin.cons x xs)

theorem recover (s : I → Bank j) (m : Msgs d) {x : Point d} {start last : K}
    (safe : Safe log) (run : Runs log (draw p d m s) x)
    (ok : checks d m x start last) {i : I} (hi : i ∈ p.list)
    (endEq : ((s i).restrict (List.ofFn x)).total 0 = last) :
    (s i).total d = start := by
  induction d generalizing s start with
  | zero =>
    rw [List.ofFn_zero] at endEq
    exact endEq.trans (show start = last from ok).symm
  | succ n ih =>
    rw [draw] at run
    obtain ⟨a,ha,h⟩ := run.bind
    obtain ⟨xs,hxs,rfl⟩ := h.map
    rw [checks,Fin.cons_zero,Fin.tail_cons] at ok
    have rep : List.ofFn (Fin.cons a xs : Point (n+1)) = a :: List.ofFn xs := by
      rw [List.ofFn_succ,Fin.cons_zero]
      simp only [Fin.cons_succ]
    rw [rep,Bank.restrict_cons] at endEq
    have next := ih (fun l => (s l).advance a) (Fin.tail m) (x := xs)
      (start := combine (m 0) a) hxs ok.2 endEq
    have clean := p.clean (fun l => (s l).bad n (m 0)) _ safe ha hi
    exact ((s i).previous (n := n) (m := m 0) (x := a) clean next).trans ok.1

end
end FormalProof4FHE.HasteBoots.HayateCubic
