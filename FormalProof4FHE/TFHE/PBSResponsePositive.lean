module
public import FormalProof4FHE.TFHE.PBSResponseStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Fixed) (z : Frame)

/-- One-sided mean over *uniformly counted* frames. The signed
average over the response is taken before discarding negative values. -/
def excess (j : ℕ) :=
  mean rows fun k => 𝔼 z, max (bias t d k z j) 0

theorem excess_nonneg (j : ℕ) : 0 ≤ excess rows t d j := by
  unfold excess mean
  exact Finset.sum_nonneg fun k _ => mul_nonneg measureReal_nonneg
    (Finset.expect_nonneg fun _ _ => le_max_right _ _)

theorem bound (i j : ℕ) :
    correction rows t b d i j ≤ 2786 * excess rows t d j := by
  rw [excess,←mean_mul]
  refine mean_le rows fun k => ?_
  refine (Finset.sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left
    (le_max_left (bias t d k z j) 0) (positive rows t b d k i z)).trans
      (mul_le_mul_of_nonneg_right (density rows t b d k i z) (le_max_right _ _))).trans_eq ?_
  rw [←Finset.mul_sum,cap,Fintype.expect_eq_sum_div_card]
  ring

def running (n : ℕ) := ∑ j ∈ Finset.range n, excess rows t d j

theorem global (n : ℕ) :
    shared rows t b d n ≤ 2786 * running rows t d n := by
  unfold shared accumulated running
  refine (Finset.sum_le_sum fun j _ => bound rows t b d (0+j) (n-1-j)).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_range_reflect]

theorem grows : Monotone (running rows t d) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun j _ _ => excess_nonneg rows t d j)
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
