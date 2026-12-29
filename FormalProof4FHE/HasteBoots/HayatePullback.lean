module
public import FormalProof4FHE.HasteBoots.HayateGkr
public import FormalProof4FHE.HasteBoots.HayateStage

@[expose] public section
/-!
# From physical BatchFold claims to a scalar source MLE

A table is an ordered sequence of blocks. The low address selects
a scalar in a block. The high address selects a physical row or a
structural zero. A repeated row has the same underlying polynomial.
The final equality holds for any map, including maps for zero padding,
half duplication and concatenation across gates.

For a normalized query a linear combination of output coordinates
must reconstruct the low equality vector. The combination is checked
on public weights position by position. We also give the canonical
six-coordinate realization with two padding lanes.
-/
namespace FormalProof4FHE.HasteBoots.HayatePullback

open HayateCandidates (Row folds_same)
open HayateGoldSix (K basis)
open HayateBatchFold (Requests)
open HayateOpening (weights)
open HayateProductLayer (dot_read)
open WhirSharedSumcheck (folds dot)
open WhirBatchFold (Bank)
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {g s m r q w d : ℕ}

/-- Restricting the low bits commutes with selecting a block. -/
theorem shifted (xs : List K) (a : Row) (block i : ℕ) :
    folds xs (fun j => a (2^xs.length*block+j)) i = folds xs a (block+i) := by
  induction xs generalizing a with
  | nil => simp [folds]
  | cons x xs ih =>
    have step : WhirSharedSumcheck.fold (fun j => a (2^(x::xs).length*block+j)) x =
        fun j => WhirSharedSumcheck.fold a x (2^xs.length*block+j) := by
      funext j
      simp only [List.length_cons,pow_succ',WhirSharedSumcheck.fold,Nat.mul_add,
        Nat.mul_assoc,Nat.add_assoc]
    rw [folds,step,ih,folds]

abbrev Map (g : ℕ) := ℕ → Option (Fin g)

def get {A : Type} [Zero A] (x : Option (Fin g)) (a : Fin g → A) : A :=
  x.elim 0 a

def concat (d : ℕ) (route : Map g) (a : Bank K g) : Row := fun i =>
  get (route (i / 2^d)) a (i % 2^d)

theorem block (xs : List K) (route : Map g) (a : Bank K g) (l : ℕ) :
    folds xs (concat xs.length route a) l =
      get (route l) (fun t => folds xs (a t) 0) := by
  have h : folds xs (fun j => concat xs.length route a (2^xs.length*l+j)) 0 =
      folds xs (get (route l) a) 0 := by
    apply folds_same (d := 0) xs _ 0 (by decide)
    intro j hj
    rw [zero_add] at hj
    unfold concat
    rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hj,add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  rw [shifted,add_zero] at h
  rw [h]
  cases route l with
  | some t => rfl
  | none =>
    change folds xs (fun _ => (0:K)) 0 = 0
    rw [← dot_read]
    simp [dot]

theorem reconstruct (xs ys : List K) (route : Map g) (a : Bank K g) (v : Fin g → K)
    (low : ∀ i, v i = folds xs (a i) 0) :
    folds (xs++ys) (concat xs.length route a) 0 = folds ys (fun i => get (route i) v) 0 := by
  rw [HayateCube.append]
  have eq : folds xs (concat xs.length route a) = fun i => get (route i) v := by
    rw [funext low]
    exact funext (block xs route a)
  rw [eq]

/-- A row occurrence and the coefficients used to recover one extension
    value from its base-lane claims. -/
structure Pull (m q w : ℕ) where
  slot : Fin m
  coeff : Fin (q*w) → K

namespace Pull

variable (e : Pull m q w) (req : Requests K s m r q w)

def value := ∑ j, e.coeff j * req.claims e.slot j
def weight : Row := fun l => ∑ j, e.coeff j * req.weights j (req.stage e.slot) l
def matchesAt (xs : List K) := ∀ l < 2^xs.length, e.weight req l = weights xs l

theorem eval (a : Bank K r) (xs : List K) (shape : e.matchesAt req xs)
    (claims : ∀ j, req.claims e.slot j = req.values a xs.length e.slot j) :
    e.value req = folds xs (a (req.addr e.slot)) 0 := by
  rw [← dot_read]
  simp only [value,claims,Requests.values,dot,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [← shape l (mem_range.mp hl),weight,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end Pull

/-- Coefficient encoding in the concrete PQ128 basis. -/
def lane (x : K) (i : Fin 8) : K :=
  if h : i.val < 6 then algebraMap NativeFields.Goldilocks K
    (basis.equivFun x ⟨i.val,h⟩) else 0

def project (i : Fin 8) : K := if h : i.val < 6 then basis ⟨i.val,h⟩ else 0

theorem projection (x : K) : (∑ i, project i * lane x i) = x := by
  have h : (∑ i : Fin 6, basis i * algebraMap NativeFields.Goldilocks K
      (basis.equivFun x i)) = x := by
    refine Eq.trans (sum_congr rfl ?_) (basis.sum_repr x)
    intro i _
    rw [mul_comm,← Algebra.smul_def]
    rfl
  refine Eq.trans ?_ h
  simp [Fin.sum_univ_succ,project,lane]

def canonical (slot : Fin m) : Pull m 1 8 := ⟨slot,project⟩

theorem decoded (req : Requests K s m r 1 8) (slot : Fin m) (xs : List K)
    (form : ∀ i l, l < 2^xs.length → req.weights i (req.stage slot) l =
      lane (weights xs l) i) : (canonical slot).matchesAt req xs := by
  intro l hl
  unfold Pull.weight
  exact (sum_congr rfl (fun i _ => congrArg ((canonical slot).coeff i * ·)
    (form i l hl))).trans (projection _)

end
end FormalProof4FHE.HasteBoots.HayatePullback
