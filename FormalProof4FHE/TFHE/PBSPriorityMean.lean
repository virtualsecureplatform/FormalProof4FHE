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
set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)

open CellShift
def expense (b : ℝ) : ℝ := b * ((867/1000) / 2^5453)

theorem expense_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ expense b := by
  unfold expense
  positivity

theorem mean_rate {b : ℝ} (hb : 0 ≤ b) :
    (𝔼 R, rate s t r reuse b R ^ 2) ≤ expense b := by
  simp only [rate,Real.sq_sqrt (energy_nonneg s t r reuse hb _)]
  simp only [energy,
    ← Finset.mul_expect,Finset.expect_sum_comm,← Finset.expect_mul]
  have hv : 0 ≤ CellShift.volume := by unfold CellShift.volume;positivity
  have he (i : Fin 2048) : (𝔼 R, norm2 (sample s t r (CellShift.index s i) reuse R)) * (b * CellShift.volume) ≤
      b * ((867/1000) / 2^5465) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (CellShift.average _ _ _ _ _) hv).trans CellShift.numeric) hb
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => he i)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,expense]
  rw [show (5465:ℕ) = 5453+12 from rfl,pow_add]
  ring
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
