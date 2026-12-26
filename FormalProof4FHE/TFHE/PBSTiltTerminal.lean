module
public import FormalProof4FHE.TFHE.PBSTiltAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
open Coupled (gain attempt pool)

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (w : Forecast) (a : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)

def last := fuel s t c lut w a stock.n (fun _ => 1) stock.n

theorem last_bound (hs : Coupled.stable s c) (hw : Works s t c lut w) :
    pool (samplingLaw stock ν laws) (last s t c lut w a) ≤
      Fintype.card RingTape * Energy.mass (budget w stock.n) := by
  have ht (y) : (attempt s t c lut y).Test 0 (fun _ => 1) :=
    ⟨le_rfl,le_rfl,fun _ _ _ => by rw [Fintype.expect_const,Real.exp_zero],
      fun _ _ _ => by rw [Fintype.expect_const];exact Real.one_le_exp (by norm_num)⟩
  have h := process s t c lut w a stock.n _ ν laws hs hw le_rfl 0 (fun _ => zero_le_one) ht
  simpa only [last,add_zero] using h


def high (u : ℝ) (R : RingTape) (x : Tape stock) :=
  let p := attempt s t c lut (words x)
  p.clean R stock.n ∧
    u + 1/2 ≤ gain (withRing s R) t c lut a (brTerms stock) x + total p w R stock.n

theorem pays (u : ℝ) (R : RingTape) (x : Tape stock) (h : high s t c lut w a u R x) :
    Real.exp u ≤ last s t c lut w a R x := by
  let p := attempt s t c lut (words x)
  have hf : p.fee stock.n ≤ 1/2 := by unfold Trial.fee;split <;> norm_num
  have he : hold s t c lut w R stock.n (fun _ => 1) (words x) =
      Real.exp (total p w R stock.n) * Real.exp (-p.fee stock.n) := by
    change (mass p w R stock.n * 1) * _ = _
    rw [mass,flag_true h.1,one_mul,mul_one]
  rw [last,fuel,he,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change u ≤ _ + gain _ _ _ _ _ (brTerms stock) _
  linarith only [h.2,hf]

theorem tail (hs : Coupled.stable s c) (hw : Works s t c lut w) (u : ℝ) :
    (𝔼 R, (samplingLaw stock ν laws).real {x | high s t c lut w a u R x}) ≤
      Real.exp (budget w stock.n - u) :=
  average_tail _ _ _ u (fuel_meas _ _ _ _ _ _ _ _ _)
    (fun R => Filter.Eventually.of_forall fun x => pays s t c lut w a u R x)
    (last_bound s t c lut w a ν laws hs hw)

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
