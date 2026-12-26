module
public import FormalProof4FHE.TFHE.PBSSmoothContain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
open Signed (marksAt onList Fingerprint)

set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
  (a : RingTape → Cipher) (j : Fin 2048)
  {ι : Type} [Fintype ι] (T : RingTape → ι → Fingerprint)

theorem mark_cell {m : ℕ} (hn : Fintype.card ι = 4^m) :
    (𝔼 R, 𝔼 u, flag (∃ i, marksAt s t r reuse a j R u = T R i)) ≤ 2^m/2^2705 := by
  let P := fun R u => ∃ i, marksAt s t r reuse a j R u = T R i
  let Q := fun R y => ∃ i, window reuse (location reuse (a R) (T R i)) y
  have hb (R) : (𝔼 y, flag (Q R y)) ≤ (Fintype.card ι:ℝ) * (1/2^5426) :=
    Four.sum_bound _ (fun i => window_bound _ _)
  have he (R u) (h : P R u) (d) : Q R (sample s t r j R u + widen d) := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,contain reuse _ _ _ hi d⟩
  have hs := transfer_sq (sample s t r j) P Q he hb
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ((mul_le_mul_of_nonneg_right (average_bound _ _ _ _) (by positivity)).trans ?_)
  rw [hn,Nat.cast_pow,Nat.cast_ofNat,div_pow,←pow_mul,mul_comm m,pow_mul]
  norm_num
  exact le_of_eq (by ring)

theorem mark_list {m : ℕ} (hn : Fintype.card ι = 4^m) :
    (𝔼 R, 𝔼 u, flag (onList s t r reuse a T R u)) ≤ 2^m/2^2694 := by
  refine le_trans (b := 𝔼 R, 𝔼 u, ∑ k, flag (∃ i, marksAt s t r reuse a k R u = T R i)) ?_ ?_
  · exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => union_flags _
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => mark_cell s t r reuse a k T hn)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
