module
public import FormalProof4FHE.TFHE.PBSApertureCount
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

def maximum : ℝ := 311 / Fintype.card Frame
theorem positive_maximum : 0 < maximum := by unfold maximum; positivity

theorem atom_le (y : Frame) : Response.kernel t d k z y ≤ maximum := by
  by_cases ha : active (Response.query t k z)
  · refine (Finset.expect_le_expect fun W _ => monoFlag fun h =>
      show successor t k z W = y from h.2).trans ?_
    exact atom t k (Response.query t k z) ha y
  simp only [Response.kernel,Response.edge,Response.keep,ha,false_and,flag_false not_false,Fintype.expect_const]
  exact positive_maximum.le

theorem density (i : ℕ) (y : Frame) :
    Response.mass rows t b d k i y ≤ maximum := by
  cases i with
  | zero =>
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (Polar.density t b (attach k 0) rows y)
    exact fun _ h => h.2
  | succ i =>
    rw [Response.mass,Response.push]
    refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (atom_le t d k z y) (positive rows t b d k i z)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left positive_maximum.le (total rows t b d k i)
end Circuit.Aperture
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
