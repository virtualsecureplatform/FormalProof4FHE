module
public import FormalProof4FHE.TFHE.PBSMosaicSample
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber

def height (i : ℕ) := 2176 - ((i:ℤ)-32768).natAbs
def pulse (x : Z) : ℝ := height x.val

theorem pulse_nonneg (x : Z) : 0 ≤ pulse x := Nat.cast_nonneg _

theorem squares (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, (i+1)^2) = n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    ring

theorem half (b : ℕ) (hb : b ≤ 32768) :
    6 * (∑ i ∈ Finset.range 32768, (b-i)^2) = b*(b+1)*(2*b+1) := by
  have hs : (∑ i ∈ Finset.range b, (b-i)^2) = ∑ i ∈ Finset.range 32768, (b-i)^2 := by
    refine Finset.sum_subset (Finset.range_mono hb) ?_
    intro i _ hi
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi))]
    rfl
  rw [←hs,← Finset.sum_range_reflect]
  have he (i : ℕ) (hi : i ∈ Finset.range b) : (b-(b-1-i))^2 = (i+1)^2 := by
    have hh := Finset.mem_range.mp hi
    rw [show b-(b-1-i) = i+1 by omega]
  rw [Finset.sum_congr rfl he]
  exact squares b
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
