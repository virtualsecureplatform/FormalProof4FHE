module
public import FormalProof4FHE.HasteBoots.HayateAtomic
public import FormalProof4FHE.HasteBoots.NativePackedZeroFirst

@[expose] public section
/-!
# Replaying every ordinary packed sumcheck round

The message has its native evaluation-vector shape. The adjacent-node
test uses lane-interleaved entries, and interpolation uses exactly the
consecutive nodes. A round's eight output coordinates share one tape.
The claim and query at the end can be checked after the source is
selected from the candidate list.
-/
namespace FormalProof4FHE.HasteBoots.HayatePacked

open NativeFields (goldilocksModulus)
open HayateAtomic (F V rare from_uniform)
open HayateCubic (Pool)
open HayateScript HayateChecks
open PackedSumcheckExecution (Tables sum roundPolynomial fold sum_fold roundPolynomial_check)
open PackedSumcheckSubclaim (Subclaim)
open NativePackedInterpolation (messagePolynomial consecutive messagePolynomial_degree)
open Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {I J T : Type} {n : ℕ} {log : Log}

structure Shape (J T : Type) where
  arity : T → ℕ
  coefficient : T → F
  indices : (t : T) → Fin (arity t) → J
  degree : ℕ
  pos : 1 ≤ degree
  bounded : ∀ t, arity t ≤ degree
  cap : degree ≤ 8

abbrev Rows (J : Type) (n : ℕ) := Tables F J n 8
abbrev Claim (n : ℕ) := Subclaim F 8 n

def nodes : PackedSumcheckRound.Node 8 ↪ F :=
  NativePackedInterpolation.nodes goldilocksModulus (by decide)

namespace Shape

variable (s : Shape J T)

abbrev degreeBound := (2*8-1)*s.degree
abbrev Msg := Fin (s.degreeBound+1) → F
abbrev Messages (n : ℕ) := Fin n → s.Msg

theorem enough : 2*8 ≤ s.degreeBound+1 := by
  unfold degreeBound
  have := s.pos
  omega

theorem small : s.degreeBound+1 ≤ 128 := by
  unfold degreeBound
  have := s.cap
  omega

theorem capacity : s.degreeBound+1 ≤ goldilocksModulus :=
  s.small.trans (by decide)

def decode (m : s.Msg) : F[X] := messagePolynomial (consecutive goldilocksModulus s.capacity) m

theorem degree_le (m : s.Msg) : (s.decode m).natDegree ≤ s.degreeBound :=
  messagePolynomial_degree _ _

def checks (a : V) (m : s.Msg) := NativePackedInterpolation.Checks s.enough a m
def next (m : s.Msg) (x : V) : V := fun l => (s.decode m).eval (x l)

variable [Fintype T]

def target (a : Rows J n) := sum s.arity s.coefficient s.indices a
def honest (a : Rows J (n+1)) := roundPolynomial nodes s.arity s.coefficient s.indices a

def risk (a : Rows J (n+1)) (m : s.Msg) (x : V) :=
  s.decode m ≠ s.honest a ∧ ∀ l, (s.decode m).eval (x l) = (s.honest a).eval (x l)

theorem price (a : Rows J (n+1)) (m : s.Msg) : rare (s.risk a m) := by
  by_cases eq : s.decode m = s.honest a
  · exact HayateAtomic.impossible _ (fun _ h => h.1 eq)
  have deg : (s.honest a).natDegree ≤ s.degreeBound :=
    PackedSumcheckRound.polynomial_degree nodes s.arity s.coefficient s.indices
      (fun j bit cell l => a j (bit,cell) l) s.degree s.bounded
  have h := PackedSumcheckProbability.all_agree_bound _ _ _ 8 eq (s.degree_le m) deg
  have same : s.risk a m = fun x => ∀ l, (s.decode m).eval (x l) = (s.honest a).eval (x l) := by
    funext x
    exact propext ⟨And.right,fun h => ⟨eq,h⟩⟩
  rw [same]
  exact from_uniform (Nat.le_of_succ_le s.small) _ h

theorem previous (a : Rows J (n+1)) (m : s.Msg) (x start : V)
    (checked : s.checks start m) (clean : ¬ s.risk a m x)
    (eq : s.next m x = s.target (fold nodes a x)) :
    start = s.target a := by
  have same : s.decode m = s.honest a := by
    by_contra ne
    apply clean
    refine ⟨ne,fun l => ?_⟩
    exact (congrFun eq l).trans (sum_fold nodes s.arity s.coefficient s.indices a x l)
  have tested : PackedSumcheckProbability.Checks nodes start (s.decode m) :=
    (NativePackedInterpolation.checks_iff goldilocksModulus s.capacity s.enough _ _).mp checked
  rw [same] at tested
  funext l
  exact (tested l).symm.trans (roundPolynomial_check nodes s.arity s.coefficient s.indices a l)

variable (p : Pool I)

def play : (n : ℕ) → s.Messages n → (I → Rows J n) → V →
    Script (Claim n × Prop) (List.replicate n false)
  | 0, _, _, start => .done (⟨.nil,start⟩,True)
  | n+1, m, a, start =>
    (HayateAtomic.play p (Equiv.refl V) (fun i => s.risk (a i) (m 0))
      (by decide) (fun _ _ => s.price _ _)).bind fun x =>
    (play n (Fin.tail m) (fun i => fold nodes (a i) x) (s.next (m 0) x)).map fun r =>
      (r.1.prepend (PackedSumcheckRound.challengePair nodes x),s.checks start (m 0) ∧ r.2)

theorem recover (m : s.Messages n) (a : I → Rows J n) (start : V)
    {r : Claim n × Prop} (safe : Safe log)
    (run : Runs log (s.play p n m a start) r) (accept : r.2) {i : I} (hi : i ∈ p.list)
    (endEq : r.1.Truthful s.arity s.coefficient s.indices (a i)) :
    start = s.target (a i) := by
  induction n generalizing start with
  | zero =>
    rw [play] at run
    cases run
    exact (Subclaim.truthful_zero_iff _ _ _ _ _).mp endEq
  | succ n ih =>
    rw [play] at run
    obtain ⟨x,hx,h⟩ := run.bind
    obtain ⟨out,hr,rfl⟩ := h.map
    have next := ih (Fin.tail m) (fun i => fold nodes (a i) x) (s.next (m 0) x)
      hr accept.2 endEq
    exact s.previous (a i) (m 0) x start accept.1
      (HayateAtomic.clean p _ _ _ _ safe hx hi) next

end Shape
end
end FormalProof4FHE.HasteBoots.HayatePacked
