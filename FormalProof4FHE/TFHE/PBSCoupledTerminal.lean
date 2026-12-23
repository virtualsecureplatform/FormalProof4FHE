module
public import FormalProof4FHE.TFHE.PBSCoupledAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (w : RoundIdx → Poly) (a : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)

def alone (R : RingTape) (x : Tape stock) := Real.exp
  (gain (withRing s R) t c lut a (brTerms stock) x)

theorem alone_meas (R : RingTape) : Measurable (alone s t c lut a R) :=
  (score_meas (σ := stock.bkSD) (weight_meas _ _ _ _) noise_meas _ _).exp

theorem alone_bound : pool (samplingLaw stock ν laws) (alone s t c lut a) ≤
    Fintype.card RingTape := by
  refine le_trans (b := ∑ _ : RingTape, (1:ℝ≥0∞)) ?_ (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one])
  apply Finset.sum_le_sum
  intro R _
  let S := withRing s R
  refine Energy.process (weight_meas S t c lut) noise_meas ?_ a (Energy.fresh S t c lut ν laws a)
  intro k hk
  have h := drawLaw (ν := ν) laws (ringSlot k ())
  rw [ringSlot,dite_eq_left hk] at h
  unfold noise
  rw [ringSlot,dite_eq_left hk]
  exact laws.br.draw h

def last := fuel s t c lut w a stock.n (fun _ => 1) stock.n

theorem last_bound (hs : stable s c) (hw : ∀ i j, |w i j| ≤ 1) :
    pool (samplingLaw stock ν laws) (last s t c lut w a) ≤
      Fintype.card RingTape * Energy.mass (∑ i, exponent (w i)) := by
  have ht (y) : (attempt s t c lut y).Test 0 (fun _ => 1) :=
    ⟨le_rfl,le_rfl,fun _ _ _ => by rw [Fintype.expect_const,Real.exp_zero],
      fun _ _ _ => by rw [Fintype.expect_const];exact Real.one_le_exp (by norm_num)⟩
  have h := process s t c lut w a stock.n _ ν laws hs hw le_rfl 0 (fun _ => zero_le_one) ht
  simpa only [last,Trial.budget,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left,add_zero] using h

def combined := blend (last s t c lut w a) (alone s t c lut a) (∑ i, exponent (w i))

theorem combined_bound (hs : stable s c) (hw : ∀ i j, |w i j| ≤ 1) :
    pool (samplingLaw stock ν laws) (combined s t c lut w a) ≤ Fintype.card RingTape :=
  blend_bound _ _ _ _ (fuel_meas _ _ _ _ _ _ _ _ _) (fuel_nonneg _ _ _ _ _ _ _ _
    (fun _ => zero_le_one) _) (alone_meas _ _ _ _ _) (fun _ _ => (Real.exp_pos _).le)
    (last_bound s t c lut w a ν laws hs hw) (alone_bound s t c lut a ν laws)

theorem combined_meas (R : RingTape) : Measurable (combined s t c lut w a R) := by
  have hf : Measurable (last s t c lut w a R) := fuel_meas _ _ _ _ _ _ _ _ _ _
  exact ((hf.mul measurable_const).add (alone_meas _ _ _ _ _ _)).mul measurable_const

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
