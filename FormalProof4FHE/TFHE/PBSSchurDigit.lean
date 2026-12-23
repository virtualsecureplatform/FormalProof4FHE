module
public import FormalProof4FHE.TFHE.PBSRectangleTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
/-- A positive weight on the fixed corner of a valid digit quadruple.
The bottom six digits and the top (wrapping) digit have different counts. -/
def value (top : Bool) (a : Fin 4) : ℕ :=
  if top then 1 else if a = 0 then 1000 else if a = 2 then 1283 else 1124

abbrev Rest := Fin 4 × Fin 4 × Fin 4

def payment (top : Bool) (a : Fin 4) (t : Rest) : ℕ :=
  if legal top (a,t) then value top t.2.2 else 0

def scale (top : Bool) : ℕ := if top then 10000 else 8064

theorem table (top : Bool) (a : Fin 4) :
    1000 * ∑ t, payment top a t ≤ scale top * value top a := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  cases top <;> fin_cases a <;> decide +kernel

theorem value_pos (top : Bool) (a : Fin 4) : 0 < value top a := by
  unfold value
  split_ifs <;> decide

def last (r : Fin 7) := decide (r.val = 6)
abbrev TailCode := Fin 7 → Rest

def rent (a : ℤ) : ℝ := ∏ r, (value (last r) (idx a r):ℝ)

theorem rent_pos (a : ℤ) : 0 < rent a :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (value_pos _ _)

def rate (a : ℤ) (t : TailCode) : ℝ :=
  ∏ r, (payment (last r) (idx a r) (t r):ℝ)

theorem rate_nonneg (a : ℤ) (t : TailCode) : 0 ≤ rate a t :=
  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
