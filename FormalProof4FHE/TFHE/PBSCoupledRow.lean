module
public import FormalProof4FHE.TFHE.PBSCoupledStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

def Earlier (m : ℕ) (F : Errors stock → ℝ) :=
  ∀ k : Fin (brTerms stock), m ≤ k.val → ∀ x y : Errors stock,
    SameExcept x y (some (.inr k)) → F x = F y

theorem earlier_mono {m n : ℕ} {F : Errors stock → ℝ} (hf : Earlier m F) (h : m ≤ n) :
    Earlier n F := fun k hk => hf k (h.trans hk)

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)

theorem weighted_fresh (F : Errors stock → ℝ) (a : ℝ) (k : ℕ) (hk : k < brTerms stock) (hf : Earlier k F) :
    IndepFun (fun x => ((Energy.score (Energy.weight s t c lut) noise stock.bkSD a k x, a * Energy.weight s t c lut k x),F (words x)))
      (noise k) (samplingLaw stock ν laws) := by
  let d := Energy.weight s t c lut
  let obs := fun x => ((Energy.score d noise stock.bkSD a k x, a * d k x),F (words x))
  have hm : Measurable obs := ((score_meas (weight_meas s t c lut) noise_meas a k).prodMk
    (measurable_const.mul (weight_meas s t c lut k))).prodMk (words_compute F)
  have hh : IndepFun obs (fun x => x (ringSlot k ())) (samplingLaw stock ν laws) := by
    apply independent_coord (coordinateLaw stock ν laws) _ hm
    intro x y h
    rw [ringSlot, dite_eq_left hk] at h
    have hw (i : ℕ) (hi : i ≤ k) : d i x = d i y :=
      congrArg Int.cast (s.predictable (backend t s) c lut h.words_eq i hi)
    have hs : Energy.sum d noise k x = Energy.sum d noise k y := by
      apply Finset.sum_congr rfl
      intro i hi
      have hj := Finset.mem_range.mp hi
      rw [hw i hj.le, noise, noise, h _ (by simp [ringSlot, hj.trans hk, Fin.ext_iff, hj.ne])]
    have hq : squares d k x = squares d k y :=
      Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (hw i (Finset.mem_range.mp hi).le)
    simp only [obs, Energy.score, hs, hq, hw k le_rfl,hf ⟨k,hk⟩ le_rfl _ _ h.words_eq]
  exact hh.comp measurable_id (quantize_measurable 32)


def gain (a : ℝ) (k : ℕ) (x : Tape stock) :=
  Energy.score (Energy.weight s t c lut) noise stock.bkSD a k x

def weighted (a : ℝ) (F : Errors stock → ℝ) (k : ℕ) :=
  ∫⁻ x : Tape stock, ENNReal.ofReal (F (words x)) * Energy.mass (gain s t c lut a k x)
    ∂samplingLaw stock ν laws

theorem one_row (a : ℝ) (F : Errors stock → ℝ) (k : ℕ)
    (hk : k < brTerms stock) (hf : Earlier k F) :
    weighted s t c lut ν laws a F (k+1) ≤ weighted s t c lut ν laws a F k := by
  let d := Energy.weight s t c lut
  have he (x : Tape stock) : gain s t c lut a (k+1) x =
      gain s t c lut a k x + a * d k x * noise k x - (stock.bkSD:ℝ)^2*(a*d k x)^2/2 := by
    simp only [gain,Energy.score,Energy.sum,squares,Finset.sum_range_succ,d]
    ring
  unfold weighted
  simp_rw [he]
  refine Coupled.step (score_meas (weight_meas s t c lut) noise_meas a k)
    (measurable_const.mul (weight_meas s t c lut k)) (noise_meas k) (words_compute F)
    (weighted_fresh s t c lut ν laws F a k hk hf) ?_
  have h := drawLaw (ν := ν) laws (ringSlot k ())
  rw [ringSlot, dite_eq_left hk] at h
  unfold noise
  rw [ringSlot, dite_eq_left hk]
  exact laws.br.draw h

theorem rows (a : ℝ) (F : Errors stock → ℝ) (m n : ℕ)
    (hm : m ≤ n) (hn : n ≤ brTerms stock) (hf : Earlier m F) :
    weighted s t c lut ν laws a F n ≤ weighted s t c lut ν laws a F m := by
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn' ih =>
    exact (one_row s t c lut ν laws a F n hn (earlier_mono hf hn')).trans (ih (by omega))

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
