module
public import FormalProof4FHE.TFHE.PBSPreciseSpectrum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable (t : Twiddles)

/-- The actual finite stock transform and integer conversion. -/
theorem fused (a b : Row stock → Poly)
    (ha : ∀ z j, |(a z j:ℝ)| ≤ maxDigit stock) (hb : ∀ z j, |(b z j:ℝ)| ≤ 2^31)
    (j : Index) :
    |(t.library stock).fused a b j - ∑ i, convolution (a i) (b i) j| ≤ 13 := by
  have ht : 0 ≤ stageTol := by norm_num [stageTol]
  let q := t.ideal.batchCall .nearest a b j
  have hn : Fintype.card (Row stock) ≤ 62 := by norm_num [Row,stock,tfhepp]
  have hl : Fintype.card (Row stock) * maxDigit stock ≤ 1023 := by
    norm_num [Row,stock,tfhepp,maxDigit]
  have hr := q.range ha hb hn hl
  change |t.ideal.decode (t.ideal.batch a b) j| ≤ 2^51 at hr
  let z := q.approx_of ht
    (fun i => t.ideal.encode_at le_rfl (a i)) (fun i => t.ideal.encode_at le_rfl (b i))
    (t.ideal.decode_at le_rfl (t.ideal.batch a b) j) le_rfl
    (by norm_num [dotError, dotTol, transformError, growth, stageTol, Row, stock, tfhepp])
    ha hb hn hl
  have he := (mixed z (transformError_nonneg ht) (expanded t.ideal a b)).trans_lt stock_cap
  change |rawConvert _ - _| ≤ _
  rw [t.batch_eq (d := 45) admissible (by decide +kernel) ha hb, rawConvert_eq hr]
  have hu : |(t.ideal.library stock).fused a b j - ∑ i, convolution (a i) (b i) j| < 14 := by
    exact_mod_cast he
  exact Int.le_of_lt_add_one hu

theorem cmux (i : RoundIdx) (a : AddressData stock) (old : Stored) (rows : KeyBlock stock)
    (b : Bool) (j : Index) : |(t.library stock).error i a old rows b j| ≤ 13 := by
  by_cases hs : skip a i = true
  · simp [Library.error, hs]
  rw [Library.error, ite_eq_right hs]
  exact fused t _ _ (digits_small a i old) (fun _ _ => signed_small _) j

def numerical (s : Setup stock) : Numerical stock 0 13 where
  gen := ((t.library stock).numerical s (stock_accuracy t) stock_caps).gen
  cmux := (t.library stock).error
  key_bound := ((t.library stock).numerical s (stock_accuracy t) stock_caps).key_bound
  cmux_bound i a old rows b j := by exact_mod_cast cmux t i a old rows b j
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
