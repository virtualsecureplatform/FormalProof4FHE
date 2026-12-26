module
public import FormalProof4FHE.TFHE.PBSApertureWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Aperture
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

/-- A bound for any location of a comparison prefix. The index j counts
the number of transitions in the shared continuation. -/
def controls (f : ℕ → ℝ) :=
  ∀ j, 0 ≤ f j ∧ ∀ i, Response.correction rows t b d i j ≤ f j

theorem ceiling : controls rows t b d (Countdown.worst rows t d) := by
  intro j
  refine ⟨?_,?_⟩
  · unfold Countdown.worst Response.mean
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg measureReal_nonneg (Countdown.positive t d k j)
  intro i
  refine Response.mean_le rows fun k => ?_
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (Countdown.le_peak t d k z j)) (positive rows t b d k i z)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (Countdown.positive t d k j) (total rows t b d k i)

def clipped (j : ℕ) := 311 * Response.excess rows t d j

theorem controls_clipped : controls rows t b d (clipped rows t d) := by
  intro j
  refine ⟨mul_nonneg (by norm_num) (excess_nonneg rows t d j),fun i => ?_⟩
  rw [clipped,Response.excess,←mean_mul]
  refine Response.mean_le rows fun k => ?_
  refine (Finset.sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left
    (le_max_left (bias t d k z j) 0) (positive rows t b d k i z)).trans
      (mul_le_mul_of_nonneg_right (density rows t b d k i z) (le_max_right _ _))).trans_eq ?_
  rw [←Finset.mul_sum,maximum,Fintype.expect_eq_sum_div_card]
  ring


theorem smaller {f g : ℕ → ℝ} (hf : controls rows t b d f) (hg : controls rows t b d g) :
    controls rows t b d (fun j => min (f j) (g j)) :=
  fun j => ⟨le_min (hf j).1 (hg j).1,fun i => le_min ((hf j).2 i) ((hg j).2 i)⟩
end Circuit.Aperture
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
