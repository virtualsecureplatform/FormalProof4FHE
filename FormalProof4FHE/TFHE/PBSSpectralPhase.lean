module
public import FormalProof4FHE.TFHE.PBSSpectralDigits
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
variable (s : Setup stock) (t : Twiddles) (R : RingTape)
local notation "S" => withRing s R

def cap (s : Setup stock) : ℝ := 8190 + highWeight s*3200

/-- The body keeps the uniform bound of 13. For each mask
coefficient, sum the spectral estimates before taking their
weighted combination with the binary or ternary key. -/
theorem sum (x : Errors stock) (c : ℤ) (lut : LUT)
    (hr : ¬heavy s R)
    (hd : squares (digitArray ((S).diff (backend t S) c x lut)) ≤ 1360800000) :
    let r := ((S).rotation (backend t S) c x lut (Precise.bounded _ t)).data
    |∑ i, (r.backend i:ℝ)| ≤ cap s := by
  intro r
  let A := (S).address c x
  let d := digitArray ((S).diff (backend t S) c x lut)
  let y := field (offset s) R
  have hb (i : RoundIdx) :
      |(r.backend i:ℝ)| ≤ 13 + highWeight s*allowance (d i) (y i) :=
    step s t R x i A rfl ((S).acc (backend t S) c x lut i.val) (A.target (i.val+1))
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hb i).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    show Fintype.card RoundIdx = 630 from Fintype.card_fin _,nsmul_eq_mul,cap]
  exact add_le_add (by norm_num)
    (mul_le_mul_of_nonneg_left (summed d y hd (le_of_not_gt hr)) (by positivity))

theorem residual_bound {u : ℕ} (r : RotationData stock u)
    (h : |∑ i, (r.backend i:ℝ)| ≤ cap s) :
    |rotationError r - ∑ k, r.term k| ≤ cap s/2^32 := by
  have heq : rotationError r - ∑ k, r.term k = (∑ i, r.backend i) / 2^32 := by
    simp only [rotationError, Fintype.sum_prod_type, RotationData.term, Finset.sum_add_distrib,
      ← Finset.sum_div]
    ring
  rw [heq,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^32)]
  exact div_le_div_of_nonneg_right h (by positivity)
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
