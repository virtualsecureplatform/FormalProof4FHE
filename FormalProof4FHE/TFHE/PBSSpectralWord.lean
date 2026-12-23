module
public import FormalProof4FHE.TFHE.PBSSpectralSum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
/-- Normalized square of a centered 32-bit word. -/
def powerOf (x : Word) : ℝ := ((x.val:ℝ)-2^31)^2/2^62

theorem squared_sum (n : ℕ) (c : ℝ) :
    6 * (∑ i ∈ Finset.range n, ((i:ℝ)-c)^2) =
      n * (((n:ℝ)-1)*(2*n-1)-6*c*(n-1)+6*c^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem power_mean : (𝔼 x, powerOf x) ≤ 333334/1000000 := by
  have ht := squared_sum (2^32) (2^31)
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)-2^31)^2) (2^32)] at ht
  rw [Fintype.expect_eq_sum_div_card]
  simp only [powerOf,← Finset.sum_div,Word,Fintype.card_fin]
  norm_num at ht ⊢
  linarith only [ht]

theorem power_range (x : Word) : 0 ≤ powerOf x ∧ powerOf x ≤ 1 := by
  have hx : (x.val:ℝ) < 2^32 := by exact_mod_cast x.isLt
  have he : |(x.val:ℝ)-2^31| ≤ 2^31 := by
    rw [abs_le]
    constructor <;> linarith only [hx,Nat.cast_nonneg (α := ℝ) x.val]
  refine ⟨by unfold powerOf;positivity,?_⟩
  rw [powerOf,div_le_iff₀ (by positivity),←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (by norm_num)
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
