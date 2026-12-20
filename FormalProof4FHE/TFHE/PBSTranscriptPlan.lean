module
public import FormalProof4FHE.TFHE.PBSSliceCellInterval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transcript
open Double Triple.Dormant
variable {n : ℕ} {X Y D : Type}
abbrev Log (n : ℕ) (Y : Type) := Fin n → Y

/-- A decision at position i may inspect the entire strictly earlier
record. It is fixed before the response at i. -/
def Prior (f : Log n Y → Fin n → D) : Prop :=
  ∀ x y i, (∀ j : Fin n, j < i → x j = y j) → f x i = f y i

variable (f : Log n Y → Log n Y)

theorem forget (h : Prior f) (x y : Log n Y) (k : ℕ) :
    ∀ i : Fin n, i.val < k → (f^[k] x) i = (f^[k] y) i := by
  induction k with
  | zero => exact fun i hi => False.elim (Nat.not_lt_zero _ hi)
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h _ _ i fun j hj => ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))

variable [Inhabited Y]

def play := f^[n] (fun _ => default)

theorem fixed (h : Prior f) : f (play f) = play f := by
  unfold play
  rw [←Function.iterate_succ_apply' f,Function.iterate_succ_apply]
  exact funext fun i => forget f h _ _ _ i i.isLt

theorem unique (h : Prior f) (y : Log n Y) : play f = y ↔ ∀ i, f y i = y i := by
  constructor
  · rintro rfl i
    exact congrFun (fixed f h) i
  intro hy
  have hh : f^[n] y = y := Function.iterate_fixed (funext hy) n
  exact (funext fun i => forget f h _ y _ i i.isLt).trans hh

omit [Inhabited Y] in
theorem respond (R : Log n Y → Fin n → D) (h : Prior R)
    (g : Fin n → D → Y) : Prior (fun x i => g i (R x i)) :=
  fun x y i e => congrArg (g i) (h x y i e)
end Circuit.Transcript
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
