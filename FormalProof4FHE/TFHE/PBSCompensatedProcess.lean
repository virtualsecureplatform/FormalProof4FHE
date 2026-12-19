module
public import FormalProof4FHE.TFHE.PBSCompensatedBack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
open Tilt (Forecast fuel fuel_meas fuel_nonneg renew retract)
open Coupled (gain attempt pool pool_le pool_base)

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (w : Forecast) (a : ℝ) (k : ℕ) (g : Stored → ℝ)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)

theorem process (hs : Coupled.stable s c) (hw : Works s t c lut w)
    (hk : k ≤ stock.n) (b : ℝ) (hg : ∀ z, 0 ≤ g z)
    {z : ℝ} (hz : admitted z) (ht : ∀ y, Test (attempt s t c lut y) b z g) :
    pool (samplingLaw stock ν laws) (fuel s t c lut w a k g k) ≤
      Fintype.card RingTape * Energy.mass (Tilt.budget w k + b) := by
  induction k generalizing g b z with
  | zero =>
    refine pool_base _ _ ?_
    intro R x
    let p := attempt s t c lut (words x)
    have hh : p.clean R 0 := fun _ h => by omega
    have hf : p.fee 0 = 0 := by simp [Trial.fee,Trial.started]
    have hg0 : gain (withRing s R) t c lut a (0 * width stock) x = 0 := by
      simp [gain,Energy.score,Energy.sum,squares]
    rw [fuel,hg0,Real.exp_zero,mul_one]
    change Tilt.mass p w R 0 * g (p.state R 0) * Real.exp (-p.fee 0) ≤ _
    simp only [Tilt.mass,flag_true hh,Tilt.total,Tilt.budget,Finset.range_zero,
      Finset.sum_empty,Trial.state_zero,hf,neg_zero,Real.exp_zero,mul_one,one_mul,zero_add]
    exact (ht (words x)).initial.trans (Real.one_le_exp (ht (words x)).cost)
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    obtain ⟨g',b',z',hg',hz',ht',hh⟩ := backward s t c lut w g b hs hw hg hz ht i
    let u := w.price i + b - b'
    refine (pool_le _ (fuel_meas s t c lut w a (k+1) g (k+1))
      (fuel_nonneg s t c lut w a (k+1) g hg (k+1))
      (fuel_meas s t c lut w a k g' (k+1)) (fuel_nonneg s t c lut w a k g' hg' (k+1))
      (Real.exp u) (renew s t c lut w a g i g' u hh)).trans ?_
    have hp := (retract s t c lut w a k g' ν laws hg' hk).trans
      (ih g' (by omega) b' hg' hz' ht')
    refine (mul_le_mul_left hp _).trans_eq ?_
    have he : Tilt.budget w (k+1) = Tilt.budget w k + w.price i := by
      rw [Tilt.budget,Finset.sum_range_succ,dite_eq_left (show k < stock.n from hk)]
      rfl
    rw [he,mul_assoc,Energy.mass,Energy.mass,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,show Tilt.budget w k + b' + u = Tilt.budget w k + w.price i + b by
        unfold u; ring]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
