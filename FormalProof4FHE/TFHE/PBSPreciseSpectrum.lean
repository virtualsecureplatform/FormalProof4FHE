module
public import FormalProof4FHE.TFHE.PBSPreciseExpanded
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable {ι : Type*} [Fintype ι] {a b : ι → Poly} {A B ε : ℝ} {j : Index}
  {converted : ℤ} {conv : Conversion}

def allowance (rows : ℕ) (A B ε : ℝ) (conv : Conversion) : ℝ :=
  rows * 1024 * A * B * (ε*(1+ε)^3 + ((1+ε)^2*(1+12*u) - 1)) + conv.radius

/-- Keep the calibration for the forward and inverse transforms.
Use the smaller dot-product allowance on the accumulation error alone. -/
theorem mixed (q : Approx a b A B ε j converted conv) (he : 0 ≤ ε)
    (h : ∀ k, ‖q.combined k - dotFD q.left q.right k‖ ≤ 12*u*products q.left q.right k) :
    |((converted - ∑ i, convolution (a i) (b i) j : ℤ):ℝ)| ≤
      allowance (Fintype.card ι) A B ε conv := by
  have hp := products_bound q.left_ok q.right_ok
  have ha : mass (q.combined - dotFD q.left q.right) ≤ 12*u * (scale ι A B * (1+ε)^2) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hp (by norm_num [u])
  have hm := (q.combined_bounds he).1
  have hd := mass_sub (q.combined - dotFD (transform ∘ a) (transform ∘ b))
    (dotFD q.left q.right - dotFD (transform ∘ a) (transform ∘ b))
  rw [sub_sub_sub_cancel_right] at hd
  have ht := hd.trans (add_le_add ha (dot_error q.left_ok q.right_ok))
  rw [Int.cast_sub, ← inverse_exact]
  refine (abs_sub_le _ q.result _).trans (add_le_add q.conversion
    ((abs_sub_le _ (inverse q.combined j) _).trans (add_le_add
      (q.inverse_ok.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm he) (by norm_num)))
      ((inverse_bound _ _ _).trans (div_le_div_of_nonneg_right ht (by norm_num)))))) |>.trans_eq ?_
  unfold allowance scale
  ring

theorem stock_cap :
    allowance (Fintype.card (Row stock)) (maxDigit stock) (2^31)
      (transformError stageTol) .nearest < 14 := by
  norm_num [allowance,Conversion.radius,transformError,growth,stageTol,stock,tfhepp,Row,maxDigit,u]
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
