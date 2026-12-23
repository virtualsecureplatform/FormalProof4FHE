module
public import FormalProof4FHE.TFHE.PBSLoggedRange
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LogLimit
open Triple.Dormant Transcript
variable {n : ℕ} (s : Setup stock) (x : Errors stock)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher)

theorem price :
    (229:ℝ) / 2048 / Fintype.card Merge.Off ≤ 1/2^6933 := by
  rw [Polar.off_size,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (2048:ℝ) = 2^11 by norm_num,←pow_mul,←pow_add]
  calc
    _ ≤ (2:ℝ)^8 * 2^6933 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by rw [←pow_add]

/-- In the comparison experiment, even a fully adaptive fixed log has
small probability because its query at each position is already given. -/
theorem point (h : Prior R) (y : Log n ColumnLaw.Cell) :
    (𝔼 z, flag (Transcript.fresh R (ColumnLaw.observe s x) z = y)) ≤
      (1/2^6933)^n := by
  let P := fun (i : Fin n) (u : Vector) => ColumnLaw.observe s x (R y i) u = y i
  have hh (i : Fin n) : (𝔼 u, flag (P i u)) ≤ 1/2^6933 :=
    (Seam.point s (Response.lowPhase s x (R y i) 0) (y i)).trans price
  simp only [fresh_iff _ _ h]
  simpa only [Fintype.card_fin] using Fiber.product_flag P _ hh
end Circuit.LogLimit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
