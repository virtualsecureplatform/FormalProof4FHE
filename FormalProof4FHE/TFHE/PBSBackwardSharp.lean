module
public import FormalProof4FHE.TFHE.PBSBackwardDiscount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
variable (v : ℕ → ℝ) (b : ℝ)

theorem compare (n : ℕ) (h : ∀ i ≤ n, ∑ j ∈ Finset.range i, v j ≤ i*b) :
    discounted v n - (∑ i ∈ Finset.range n, v i) * weight n ≤
      harmonic n*b - n*b*weight n := by
  induction n with
  | zero => simp [discounted,harmonic]
  | succ n ih =>
    have hu := ih fun i hi => h i (by omega)
    have he := mul_le_mul_of_nonneg_right (h (n+1) le_rfl)
      (sub_nonneg.mpr (antitone (show n ≤ n+1 by omega)))
    rw [Finset.sum_range_succ,Nat.cast_succ] at he
    unfold discounted harmonic at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ]
    linarith only [hu,he]

theorem sharp (n : ℕ) (h : ∀ i ≤ n, ∑ j ∈ Finset.range i, v j ≤ i*b) :
    discounted v n ≤ harmonic n*b := by
  have he := mul_le_mul_of_nonneg_right (h n le_rfl) (positive n).le
  linarith only [compare v b n h,he]

theorem optimal (n : ℕ) :
    discounted (fun _ => b) n = harmonic n*b := by
  simp only [discounted,harmonic,← Finset.mul_sum]
  ring
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
