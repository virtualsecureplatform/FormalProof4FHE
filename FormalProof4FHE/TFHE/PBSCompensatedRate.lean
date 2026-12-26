module
public import FormalProof4FHE.TFHE.PBSCompensatedTest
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
/-- Use a slightly higher tilt in the projection estimate and reserve
the difference for the adaptive energy of the preceding round. -/
structure Pair where
  low : Rate
  high : Rate
  space : 384 * low.value ≤ 383 * high.value

def fraction (r : Pair) := tilt r.low / tilt r.high

variable (r : Pair)

theorem fraction_pos : 0 < fraction r := div_pos (Dyadic.tilt_pos _) (Dyadic.tilt_pos _)

theorem fraction_le : fraction r ≤ 383/384 := by
  rw [fraction,div_le_div_iff₀ (Dyadic.tilt_pos _) (by norm_num)]
  rw [mul_comm]
  unfold tilt
  exact_mod_cast r.space

theorem fraction_lt : fraction r < 1 :=
  lt_of_le_of_lt (fraction_le r) (by norm_num)

theorem fraction_mul : fraction r * tilt r.high = tilt r.low :=
  div_mul_cancel₀ _ (Dyadic.tilt_pos _).ne'

def admitted (h : ℝ) : Prop := 0 ≤ h ∧ h ≤ 1/(384*147456)

theorem zero : admitted 0 := ⟨le_rfl,by norm_num⟩

theorem combined (p : Trial) (ha : ActiveKey p.s)
    (j i : RoundIdx) (old : Stored) (hl : Live p.addr i old)
    {c h : ℝ} {f : Stored → ℝ} (hh : admitted h)
    (hf : (𝔼 W, Real.exp (f (p.step i old W))) ≤ Real.exp c) :
    (𝔼 W, Real.exp (fraction r * f (p.step i old W) +
      h * surplus p.addr j (p.step i old W))) ≤ Real.exp (fraction r*c) := by
  let v := 1 - fraction r
  have hv : 0 < v := sub_pos.mpr (fraction_lt r)
  have hs : h/v ≤ 1/147456 := by
    rw [div_le_iff₀ hv]
    unfold v
    linarith only [fraction_le r,hh.2]
  have hd := light p j ha i old hl _ (div_nonneg hh.1 hv.le) hs
  rw [← Real.exp_zero] at hd
  have he := joint (fraction_pos r).le hv.le (by unfold v; ring) hf hd
  simpa only [←mul_assoc,mul_div_cancel₀ _ hv.ne',mul_zero,add_zero] using he

theorem corrected (p : Trial) (ha : ActiveKey p.s)
    (j : RoundIdx) {c h u : ℝ} {f : Stored → ℝ} (hu : admitted u)
    (hf : Test p c h (fun z => Real.exp (f z))) :
    Test p (fraction r * c) (fraction r * h)
      (fun z => Real.exp (fraction r * f z + u * surplus p.addr j z)) where
  cost := mul_nonneg (fraction_pos r).le hf.cost
  budget i old := by
    rw [mul_assoc,←mul_add]
    exact mul_nonneg (fraction_pos r).le (hf.budget _ _)
  initial := Real.exp_le_one_iff.mpr (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (fraction_pos r).le (Real.exp_le_one_iff.mp hf.initial))
    (mul_nonpos_of_nonneg_of_nonpos hu.1 (start _ _ _)))
  fresh i old he := by
    rw [mul_assoc,←mul_add]
    exact combined r p ha j i old (fine_live he) hu (hf.fresh i old he)
  coarse i old he := by
    refine (combined r p ha j i old he hu (hf.coarse i old he)).trans ?_
    rw [Real.exp_le_exp]
    linarith only [fraction_le r]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
