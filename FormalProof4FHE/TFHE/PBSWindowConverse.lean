module
public import FormalProof4FHE.TFHE.PBSWindowBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

theorem affine_sum (b : ℝ) (h g : ℕ) :
    (∑ i ∈ Finset.range h, (↑(g+i+1:ℕ):ℝ)*b) =
      h * (g + (h+1)/2) * b := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

/-- A necessary test on the same signed functional. -/
theorem necessary (hd : 42 ≤ d) (h g : ℕ)
    (hc : ∀ n, price rows t b d n ≤ (n+1:ℕ)*(1/2^40)) :
    discrepancy rows t b d h g ≤ h * (g + (h+1)/2) * (1/2^40) := by
  have hu : total (risk rows t b d) h g ≤ h * (g + (h+1)/2) * (1/2^40) := by
    rw [← affine_sum]
    exact Finset.sum_le_sum fun i _ => (below rows t b hd _).trans (hc _)
  have hz : 0 ≤ total (risk rows t b d) h 0 :=
    Finset.sum_nonneg fun _ _ => nonnegative _ _ _ _ _
  have hv := mul_nonneg (Nat.cast_nonneg (α := ℝ) g)
    (sub_nonneg.mpr (monotone rows t b d (Nat.zero_le h)))
  linarith only [hu,hz,hv,balance rows t b hd h g]
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
