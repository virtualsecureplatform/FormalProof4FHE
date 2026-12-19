module
public import FormalProof4FHE.TFHE.PBSWindowBalance
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
set_option exponentiation.threshold 1024
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

theorem total_le (p : ℕ → ℝ) (hp : Monotone p) (h : ℕ) :
    total p h 0 ≤ h*p h := by
  refine (Finset.sum_le_sum fun i hi => hp (show 0+i ≤ h by
    simpa using (Finset.mem_range.mp hi).le)).trans ?_
  simp

theorem le_total (p : ℕ → ℝ) (hp : Monotone p) (h g : ℕ) :
    g * p h ≤ total p g h := by
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => hp (Nat.le_add_right h i))
  simp

theorem compare (hd : 42 ≤ d) (h g : ℕ) :
    h * risk rows t b d g ≤ h * risk rows t b d h +
      (g * risk rows t b d h + discrepancy rows t b d h g) := by
  have hm := monotone rows t b d
  have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) g) (nonnegative rows t b d 0)
  linarith only [le_total _ hm g h,total_le _ hm h,balance rows t b hd h g,hz]

theorem test (hd : 42 ≤ d) {h g i : ℕ} (hp : 0 < h) (hg : g ≤ i)
    {a u : ℝ} (hh : risk rows t b d h ≤ a)
    (ht : discrepancy rows t b d h i ≤ u)
    (he : 1/2^630 + a ≤ 1/2^40)
    (hc : i*a + u ≤ h * (g*(1/2^40))) :
    price rows t b d g ≤ (g+1:ℕ)*(1/2^40) := by
  have hv := (compare rows t b hd h i).trans (add_le_add
    (mul_le_mul_of_nonneg_left hh (by positivity))
    ((add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) ht).trans hc))
  rw [← mul_add] at hv
  have hl := (monotone rows t b d hg).trans (le_of_mul_le_mul_left hv (by positivity))
  refine (above rows t b hd g).trans ?_
  rw [Nat.cast_succ,add_mul,one_mul]
  linarith only [he,hl]
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
