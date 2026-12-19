module
public import FormalProof4FHE.TFHE.PBSCoupledTerminal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

theorem arithmetic_mean (n : ℕ) (u v b d : ℝ) (hd : d ≤ 1/2)
    (h : n * Real.log 2 ≤ v + (u - b - 1/2)/2) :
    (2:ℝ)^n ≤ (Real.exp u * Real.exp (-d) * Real.exp v * Real.exp (-b) + Real.exp v) * (1/2) := by
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  have ht : (2:ℝ)^n ≤ Real.exp (v + (u - b - d)/2) := by
    have hb := Real.exp_le_exp.mpr (show n * Real.log 2 ≤ v + (u - b - d)/2 by linarith)
    rwa [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hb
  refine ht.trans ?_
  have he : Real.exp (u + -d + v + -b) = Real.exp v * Real.exp ((u-b-d)/2)^2 := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he,Real.exp_add]
  linarith only [mul_nonneg (Real.exp_pos v).le (sq_nonneg (Real.exp ((u-b-d)/2)-1))]


open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (w : RoundIdx → Poly) (a : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)


def high (n : ℕ) (R : RingTape) (x : Tape stock) :=
  let p := attempt s t c lut (words x)
  p.clean R stock.n ∧
    n * Real.log 2 ≤ gain (withRing s R) t c lut a (brTerms stock) x +
      (p.actual w R - (∑ i, exponent (w i)) - 1/2) / 2

theorem pays (n : ℕ) (R : RingTape) (x : Tape stock) (h : high s t c lut w a n R x) :
    2^n ≤ combined s t c lut w a R x := by
  let p := attempt s t c lut (words x)
  have hf : p.fee stock.n ≤ 1/2 := by unfold Trial.fee;split <;> norm_num
  have ht : p.total w R stock.n = p.actual w R := by
    simp only [Trial.total,Trial.actual,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left]
  have he : hold s t c lut w R stock.n (fun _ => 1) (words x) =
      Real.exp (p.actual w R) * Real.exp (-p.fee stock.n) := by
    change (p.weight w R stock.n * 1) * _ = _
    rw [Trial.weight,flag_true h.1,ht,one_mul,mul_one]
  rw [combined,blend,last,fuel,he,alone]
  exact arithmetic_mean n _ _ _ _ hf h.2

theorem tail (hs : stable s c) (hw : ∀ i j, |w i j| ≤ 1) (n : ℕ) :
    (𝔼 R, (samplingLaw stock ν laws).real {x | high s t c lut w a n R x}) ≤ 1/2^n :=
  average_tail _ _ n (combined_meas s t c lut w a)
    (fun R => Filter.Eventually.of_forall fun x => pays s t c lut w a n R x)
    (combined_bound s t c lut w a ν laws hs hw)

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
