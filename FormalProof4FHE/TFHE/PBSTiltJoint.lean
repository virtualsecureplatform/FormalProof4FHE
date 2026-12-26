module
public import FormalProof4FHE.TFHE.PBSTiltBack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Coupled (gain gain_move rows pool)

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (w : Forecast) (a : ℝ) (k : ℕ) (g : Stored → ℝ)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)

def fuel (l : ℕ) (R : RingTape) (x : Tape stock) :=
  hold s t c lut w R k g (words x) *
    Real.exp (gain (withRing s R) t c lut a (l * width stock) x)

theorem fuel_meas (l : ℕ) (R : RingTape) : Measurable (fuel s t c lut w a k g l R) :=
  (words_compute (hold s t c lut w R k g)).mul
    (score_meas (σ := stock.bkSD) (weight_meas (withRing s R) t c lut) noise_meas
      a (l * width stock)).exp

theorem fuel_nonneg (hg : ∀ z, 0 ≤ g z) (l : ℕ) (R : RingTape) (x : Tape stock) :
    0 ≤ fuel s t c lut w a k g l R x :=
  mul_nonneg (hold_nonneg s t c lut w R k g hg (words x)) (Real.exp_pos _).le

omit [IsProbabilityMeasure ν] in
theorem fuel_pool (hg : ∀ z, 0 ≤ g z) (l : ℕ) :
    pool (samplingLaw stock ν laws) (fuel s t c lut w a k g l) =
      ∑ R, Coupled.weighted (withRing s R) t c lut ν laws a (hold s t c lut w R k g) (l * width stock) := by
  apply Finset.sum_congr rfl
  intro R _
  simp only [fuel,Coupled.weighted,Energy.mass,ENNReal.ofReal_mul (hold_nonneg s t c lut w R k g hg _)]

theorem retract (hg : ∀ z, 0 ≤ g z) (hk : k+1 ≤ stock.n) :
    pool (samplingLaw stock ν laws) (fuel s t c lut w a k g (k+1)) ≤
      pool (samplingLaw stock ν laws) (fuel s t c lut w a k g k) := by
  rw [fuel_pool s t c lut w a k g ν laws hg,fuel_pool s t c lut w a k g ν laws hg]
  exact Finset.sum_le_sum fun R _ => rows (withRing s R) t c lut ν laws a _
    _ _ (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ hk)
      (fixed s t c lut w R k g (by omega))

theorem renew (i : RoundIdx) (g' : Stored → ℝ) (u : ℝ)
    (hh : ∀ R y, (𝔼 U, hold s t c lut w (Function.update R i U) (i.val+1) g y) ≤
      hold s t c lut w R i.val g' y * Real.exp u) (x : Tape stock) :
    (𝔼 R, fuel s t c lut w a (i.val+1) g (i.val+1) R x) ≤
      (𝔼 R, fuel s t c lut w a i.val g' (i.val+1) R x) * Real.exp u := by
  rw [refresh _ i,Finset.expect_mul]
  apply Finset.expect_le_expect
  intro R _
  simp only [fuel,gain_move]
  rw [← Finset.expect_mul,mul_right_comm _ _ (Real.exp u)]
  exact mul_le_mul_of_nonneg_right (hh _ _) (Real.exp_pos _).le

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
