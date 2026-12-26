module
public import FormalProof4FHE.TFHE.PBSResponseLink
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

/-- These are deterministic weights in a finite sum. They only
integrate one local response and do not modify the evaluator. -/
def push (p : Frame → ℝ) (y : Frame) :=
  ∑ z, p z * kernel t d k z y

def mass : ℕ → Frame → ℝ
  | 0 => Window.mass rows t b d 0 (attach k 0)
  | i+1 => push t d k (mass i)

theorem positive (i : ℕ) (y : Frame) :
    0 ≤ mass rows t b d k i y := by
  induction i generalizing y with
  | zero => exact measureReal_nonneg
  | succ i ih =>
    rw [mass,push]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih z) (nonneg t d k z y)

theorem total (i : ℕ) : ∑ z, mass rows t b d k i z ≤ 1 := by
  induction i with
  | zero =>
    have he := Transport.partition ν (Window.live t b d 0 (attach k 0))
      (state t b 0 (attach k 0))
    refine le_trans he.symm.le ?_
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  | succ i ih =>
    simp only [mass,push]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) ih
    rw [←Finset.mul_sum]
    exact mul_le_of_le_one_right (positive rows t b d k i z) (row t d k z)

theorem density (i : ℕ) (y : Frame) :
    mass rows t b d k i y ≤ cap := by
  cases i with
  | zero =>
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (Backward.density rows t b (attach k 0) y)
    exact fun _ h => h.2
  | succ i =>
    rw [mass,push]
    refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (atom_le t d k z y) (positive rows t b d k i z)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left cap_pos.le (total rows t b d k i)
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
