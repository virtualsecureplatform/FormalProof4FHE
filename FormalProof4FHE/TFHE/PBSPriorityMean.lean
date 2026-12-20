module
public import FormalProof4FHE.TFHE.PBSPriorityEnergy
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Signed (marksAt onList Fingerprint)
open AngleCount (discount)
set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)

open Folded
def expense (b : ℝ) : ℝ := b * ((discount:ℝ)^2 / 2^5436)

theorem expense_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ expense b := by
  unfold expense
  positivity

theorem mean_rate {b : ℝ} (hb : 0 ≤ b) :
    (𝔼 R, rate s t r reuse b R ^ 2) ≤ expense b := by
  simp only [rate,Real.sq_sqrt (energy_nonneg s t r reuse hb _)]
  simp only [energy,
    ← Finset.mul_expect,Finset.expect_sum_comm,← Finset.expect_mul]
  have hv : 0 ≤ Folded.volume := by unfold Folded.volume;positivity
  have he (i : Fin 2048) : (𝔼 R, norm2 (sample s t r i reuse R)) * (b * Folded.volume) ≤
      b * ((discount:ℝ)^2 / 2^5458) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (AngleCount.folded_average _ _ _ _ _) hv).trans AngleCount.folded_price) hb
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => he i)) (by norm_num : (0:ℝ) ≤ 2048)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,expense]
  ring
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
