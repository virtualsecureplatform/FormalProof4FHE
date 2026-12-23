module
public import FormalProof4FHE.TFHE.PBSCompensatedProcess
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
open Tilt (Forecast last fuel_meas pays high average_tail)
open Coupled (gain attempt pool)

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (w : Forecast) (a : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)

theorem last_bound (hs : Coupled.stable s c) (hw : Works s t c lut w) :
    pool (samplingLaw stock ν laws) (last s t c lut w a) ≤
      Fintype.card RingTape * Energy.mass (Tilt.budget w stock.n) := by
  have ht (y) : (attempt s t c lut y).Test 0 (fun _ => 1) :=
    ⟨le_rfl,le_rfl,fun _ _ _ => by rw [Fintype.expect_const,Real.exp_zero],
      fun _ _ _ => by rw [Fintype.expect_const];exact Real.one_le_exp (by norm_num)⟩
  have h := process s t c lut w a stock.n _ ν laws hs hw le_rfl 0 (fun _ => zero_le_one) zero (fun y => ordinary _ (ht y))
  simpa only [last,add_zero] using h


theorem tail (hs : Coupled.stable s c) (hw : Works s t c lut w) (u : ℝ) :
    (𝔼 R, (samplingLaw stock ν laws).real {x | high s t c lut w a u R x}) ≤
      Real.exp (Tilt.budget w stock.n - u) :=
  average_tail _ _ _ u (fuel_meas _ _ _ _ _ _ _ _ _)
    (fun R => Filter.Eventually.of_forall fun x => pays s t c lut w a u R x)
    (last_bound s t c lut w a ν laws hs hw)
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
