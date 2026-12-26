module
public import FormalProof4FHE.TFHE.PBSSpectralRate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
variable (a b : Row stock → Poly)
    (ha : ∀ z j, |(a z j:ℝ)| ≤ maxDigit stock) (hb : ∀ z j, |(b z j:ℝ)| ≤ 2^31)
    (j : Index)

theorem stock_size : Fintype.card (Row stock) ≤ 62 ∧ Fintype.card (Row stock) * maxDigit stock ≤ 1023 := by
  norm_num [Row,stock,tfhepp,maxDigit]

include ha hb in
theorem ideal (f : Arithmetic) :
    |(((f.library stock).fused a b j - ∑ i, convolution (a i) (b i) j : ℤ):ℝ)| ≤
      allowance a b := by
  let q := f.batchCall .nearest a b j
  have hc : |((f.library stock).fused a b j:ℝ) - f.decode (f.batch a b) j| ≤ 1/2 :=
    (q.convert (q.range ha hb stock_size.1 stock_size.2)).trans_eq
      (by norm_num [Conversion.radius])
  have he : |f.decode (f.batch a b) j - inverse (expand (f.batch a b)) j| ≤
      eps * mass (expand (f.batch a b)) / 1024 :=
    (f.decode_at le_rfl (f.batch a b) j).error (by norm_num [stageTol]) le_rfl
  obtain ⟨hm,hd⟩ := mixed f a b
  rw [Int.cast_sub,←inverse_exact]
  refine (abs_sub_le _ (f.decode (f.batch a b) j) _).trans (add_le_add hc
    ((abs_sub_le _ (inverse (expand (f.batch a b)) j) _).trans (add_le_add
      (he.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm eps_nonneg) (by norm_num)))
      ((inverse_bound _ _ _).trans (div_le_div_of_nonneg_right hd (by norm_num)))))) |>.trans_eq ?_
  unfold allowance factor
  ring

include ha hb in
theorem fused (t : Twiddles) :
    |(((t.library stock).fused a b j - ∑ i, convolution (a i) (b i) j : ℤ):ℝ)| ≤
      allowance a b := by
  let q := t.ideal.batchCall .nearest a b j
  have hr := q.range ha hb stock_size.1 stock_size.2
  change |t.ideal.decode (t.ideal.batch a b) j| ≤ 2^51 at hr
  change |((rawConvert _ - _ : ℤ):ℝ)| ≤ _
  rw [t.batch_eq (d := 45) admissible (by decide +kernel) ha hb,rawConvert_eq hr]
  exact ideal a b ha hb j t.ideal
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
