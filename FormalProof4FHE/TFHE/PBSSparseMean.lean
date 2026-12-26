module
public import FormalProof4FHE.TFHE.PBSSparseHit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (bs : List Op) (b m h : ℕ)
set_option exponentiation.threshold 18000

theorem fixed (f : Triple.Secret → RingTape → RowWords → ℝ) {c : ℝ}
    (hf : ∀ s r, (𝔼 R, f s R r) ≤ c) :
    Hybrid.mean rows (fun a : Hybrid.Base n => f a.1.1 a.1.2.1 a.1.2.2) ≤ c := by
  refine le_trans ?_ (Logged.normalized rows n c).le
  simp only [Hybrid.mean,Fintype.sum_prod_type (α₁ := Response.Fixed),
    Fintype.sum_prod_type (α₁ := Triple.Secret),Fintype.sum_prod_type (α₁ := RingTape)]
  refine Finset.sum_le_sum fun s _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have law (R) : (Hybrid.base rows n).real {((s,R,r),x)} =
      (Hybrid.base rows n).real {((s,0,r),x)} := by
    simp only [Hybrid.base,Response.fixedLaw,measureReal_def,
      ← Set.singleton_prod_singleton,Measure.prod_prod,uniform_singleton]
  simp only [law,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have hh := hf s r
  rw [← Fintype.expect_const (ι := RingTape) c,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card] at hh
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < Fintype.card RingTape)).mp hh

theorem mean_rate (hc : m + 2*h ≤ 2690) :
    Hybrid.mean rows (fun a : Hybrid.Base n =>
      rate (secret a.1.1) t a.1.2.2 a.1.2.1 m) ≤ 1/2^h :=
  fixed rows (fun s R r => rate (secret s) t r R m) fun _ _ => average _ _ _ hc
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
