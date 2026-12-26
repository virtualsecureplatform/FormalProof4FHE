module
public import FormalProof4FHE.TFHE.PBSAngleCountDensity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Folded
open Signed (marksAt onList Fingerprint)

set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
  (a : RingTape → Cipher) (j : Fin 2048)
  {ι : Type} [Fintype ι] (T : RingTape → ι → Fingerprint)

theorem positive : 0 < (discount:ℝ) := by norm_num [discount]

theorem mark_cell {b : ℝ} (hb₀ : 0 ≤ b) (hn : (Fintype.card ι:ℝ) ≤ b^2 * 2^5436) :
    (𝔼 R, 𝔼 u, flag (∃ i, marksAt s t r reuse a j R u = T R i)) ≤ (discount:ℝ) * b/2048 := by
  let P := fun R u => ∃ i, marksAt s t r reuse a j R u = T R i
  let Q := fun R y => ∃ i, window (location reuse (a R) (T R i)) y
  have hb (R) : (𝔼 y, flag (Q R y)) ≤ (Fintype.card ι:ℝ) * Folded.volume :=
    Four.sum_bound _ (fun i => window_bound _)
  have he (R u) (h : P R u) (d) : Q R (sample s t r j reuse R u + spread d) := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,contain reuse _ _ _ hi d⟩
  have hs := transfer_sq (sample s t r j reuse) P Q he hb
  have hpos := positive
  apply le_of_sq_le_sq _ (by positivity)
  have hv : 0 ≤ Folded.volume := by unfold Folded.volume;positivity
  refine hs.trans ((mul_le_mul_of_nonneg_right (folded_average _ _ _ _ _) (by positivity)).trans ?_)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left folded_price (by positivity : 0 ≤ (Fintype.card ι:ℝ))).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ (discount:ℝ)^2/2^5458)).trans_eq ?_
  rw [div_pow,mul_pow,mul_assoc,← mul_div_assoc]
  norm_num
  ring

theorem mark_list {b : ℝ} (hb₀ : 0 ≤ b) (hn : (Fintype.card ι:ℝ) ≤ b^2 * 2^5436) :
    (𝔼 R, 𝔼 u, flag (onList s t r reuse a T R u)) ≤ (discount:ℝ) * b := by
  refine le_trans (b := 𝔼 R, 𝔼 u, ∑ k, flag (∃ i, marksAt s t r reuse a k R u = T R i)) ?_ ?_
  · exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => union_flags _
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => mark_cell s t r reuse a k T hb₀ hn)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)
end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
