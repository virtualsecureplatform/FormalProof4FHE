module
public import FormalProof4FHE.HasteBoots.HayateComponent

@[expose] public section
/-!
# Simultaneous packed equality tests on overlapping coordinates

A full accumulator query tests continuity. The endpoints share its
coefficient and half coordinates but skip the intervening row bits.
Switching reconstruction uses one full query per gate. A single
nonzero residual suffices even if the same vector of challenges
tests the final accumulator for every gate.
-/
namespace FormalProof4FHE.HasteBoots.HayateEquality

open HayateAtomic (F V rare from_uniform)
open HayateMatrix (Table Point Source Certificate)
open HayateCubic (Pool)
open HayatePacked (nodes)
open HayateScript HayateChecks
open HayateBundles (Tuple)
open HayateComponent (Component)
open PackedSumcheckRound (challengePair factorPolynomial factorPolynomial_node
  factorPolynomial_degree challengePair_fold)
open PackedSumcheckSubclaim (Query)
open MatrixFold (Cube foldFirst)
open Polynomial OracleComp
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {I J : Type} {n d r : ℕ} {log : Log} {bs : List Bool}

theorem vanish (a : Table (n+1)) (nonzero : a ≠ 0) (b : V → Prop)
    (why : ∀ x, b x → foldFirst (challengePair nodes x) a = 0) : rare b := by
  obtain ⟨⟨bit,cell⟩,h⟩ := Function.ne_iff.mp nonzero
  obtain ⟨lane,ne⟩ := Function.ne_iff.mp h
  let p := factorPolynomial nodes (fun bit => a (bit,cell))
  have nz : p ≠ 0 := by
    intro eq
    have ht : p.eval (nodes (bit,lane)) = a (bit,cell) lane := factorPolynomial_node _ _ _ _
    rw [eq,eval_zero] at ht
    exact ne ht.symm
  apply from_uniform (d := 15) (by decide)
  refine le_trans (prEvent_mono _ _ _ ?_)
    (PackedSumcheckProbability.all_agree_bound p 0 15 8 nz
      (factorPolynomial_degree _ _) (by simp))
  intro x hx l
  rw [eval_zero]
  exact (challengePair_fold nodes x (fun bit => a (bit,cell)) l).symm.trans
    (congrFun (congrFun (why x hx) cell) l)

inductive Track : ℕ → Type where
  | done : Track 0
  | take {n : ℕ} (rest : Track n) : Track (n+1)
  | skip {n : ℕ} (rest : Track n) : Track (n+1)

namespace Track

def vars : {n : ℕ} → Track n → ℕ
  | _, .done => 0
  | _, .take rest => rest.vars + 1
  | _, .skip rest => rest.vars

def tail : Track (n+1) → Track n
  | .take rest | .skip rest => rest

def step : (t : Track (n+1)) → Table t.vars → V → Table t.tail.vars
  | .take _, a, x => foldFirst (challengePair nodes x) a
  | .skip _, a, _ => a

def query : {n : ℕ} → (t : Track n) → (Fin n → V) → Point t.vars
  | _, .done, _ => .nil
  | _, .take rest, x => .cons (challengePair nodes (x 0)) (rest.query (Fin.tail x))
  | _, .skip rest, x => rest.query (Fin.tail x)

theorem next (t : Track (n+1)) (a : Table t.vars) (x : V) (xs : Fin n → V) :
    (t.query (Fin.cons x xs)).fold a = (t.tail.query xs).fold (t.step a x) := by
  cases t <;> simp only [query,Fin.cons_zero,Fin.tail_cons] <;> rfl

theorem price (t : Track (n+1)) (a : Table t.vars) (nonzero : a ≠ 0)
    (b : V → Prop) (why : ∀ x, b x → t.step a x = 0) : rare b := by
  cases t with
  | skip _ => exact HayateAtomic.impossible _ (fun x h => nonzero (why x h))
  | take _ => exact vanish a nonzero b why

def full : (n : ℕ) → Track n
  | 0 => .done
  | n+1 => .take (full n)

def prepend (keep : Bool) (s : Track n) : (m : ℕ) → Track (n+m)
  | 0 => s
  | m+1 => if keep then .take (prepend keep s m) else .skip (prepend keep s m)

/-- Low seven coefficient bits and the final half bit. -/
def endpoints : Track 18 := prepend true (prepend false (full 1) 10) 7

theorem sizes : endpoints.vars = 8 ∧ (full 18).vars = 18 ∧ (full 8).vars = 8 := by decide

end Track

abbrev Tables (t : J → Track n) := ∀ j, Table (t j).vars

def lost (t : J → Track (n+1)) (a : Tables t) (x : V) :=
  (∃ j, a j ≠ 0) ∧ ∀ j, (t j).step (a j) x = 0

theorem loss_bound (t : J → Track (n+1)) (a : Tables t) : rare (lost t a) := by
  by_cases h : ∃ j, a j ≠ 0
  · obtain ⟨j,ne⟩ := h
    exact (t j).price (a j) ne _ (fun _ h => h.2 j)
  exact HayateAtomic.impossible _ (fun _ err => h err.1)

variable (p : Pool I)

def play : (n : ℕ) → (t : J → Track n) → (I → Tables t) →
    Script (Fin n → V) (List.replicate n false)
  | 0, _, _ => .done Fin.elim0
  | n+1, t, a =>
    (HayateAtomic.play p (Equiv.refl V) (fun i => lost t (a i)) (by decide)
      (fun _ _ => loss_bound _ _)).bind fun x =>
    (play n (fun j => (t j).tail) (fun i j => (t j).step (a i j) x)).map fun xs =>
      Fin.cons x xs

theorem recover (t : J → Track n) (a : I → Tables t) {x : Fin n → V}
    (safe : Safe log) (run : Runs log (play p n t a) x) {i : I} (mem : i ∈ p.list)
    (ok : ∀ j, ((t j).query x).fold (a i j) = 0) : ∀ j, a i j = 0 := by
  induction n with
  | zero =>
    intro j
    have h (s : Track 0) (v : Table s.vars) (hz : (s.query x).fold v = 0) : v = 0 := by
      cases s
      funext cell
      cases cell
      exact hz
    exact h (t j) (a i j) (ok j)
  | succ n ih =>
    rw [play] at run
    obtain ⟨z,hz,rest⟩ := run.bind
    obtain ⟨xs,hxs,rfl⟩ := rest.map
    have done := ih (fun j => (t j).tail) (fun i j => (t j).step (a i j) z)
      hxs (fun j => ((t j).next (a i j) z xs).symm.trans (ok j))
    intro j
    by_contra ne
    exact HayateAtomic.clean p _ _ _ _ safe hz mem ⟨⟨j,ne⟩,done⟩

def component (pool : Pool (Tuple r)) (t : J → Track n)
    (f : ∀ j, Source r d (t j).vars) :
    Component pool d bs (Fin n → V) (List.replicate n false) where
  play := play pool n t (fun u j => (f j).table (HayateBase.rows d u))
  check := fun _ => True
  linked := fun x stage => ∀ j,
    Nonempty (Certificate (f j) stage.batch.req ((t j).query x) 0)
  holds := fun _ u => ∀ j, (f j).table (HayateBase.rows d u) = 0
  recover := by
    intro log x safe run _ stage same base link u mem claims
    apply recover pool t _ safe run mem
    intro j
    obtain ⟨cert⟩ := link j
    exact (HayateMatrix.recover cert base (same.symm ▸ mem) claims).symm

end
end FormalProof4FHE.HasteBoots.HayateEquality
