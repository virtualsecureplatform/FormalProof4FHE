module
public import FormalProof4FHE.TFHE.PBSCompensatedWork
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
open Tilt (Forecast mass mass_nonneg resample)
variable (p : Trial) (w : Forecast)

theorem refresh_bound (R : RingTape) (i : RoundIdx) (hr : angle p.addr i % 2048 ≠ 0)
    {c h : ℝ} {g : Stored → ℝ} (hg : Test p c h g) :
    (𝔼 W, mass p w (Function.update R i W) (i.val+1) *
      g (p.state (Function.update R i W) (i.val+1))) ≤
    mass p w R i.val * Real.exp (w.term i (p.state R i.val) +
      h * surplus p.addr i (p.state R i.val)) *
      Real.exp (c + (p.fee (i.val+1) - p.fee i.val)) := by
  simp only [resample,p.state_resample,←Finset.mul_expect]
  rw [Real.exp_add (w.term _ _),←mul_assoc,mul_assoc _ (flag _),
    mul_assoc _ (Real.exp (h * _)),←Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mass_nonneg p _ _ _) (Real.exp_pos _).le)
  let e := h * surplus p.addr i (p.state R i.val)
  have hc : c+e ≤ e + (c + (p.fee (i.val+1) - p.fee i.val)) := by
    linarith only [p.fee_mono i.val]
  by_cases hs : p.started i.val
  · by_cases hf : Fine p.addr i (p.state R i.val)
    · rw [flag_true (show ¬p.omitted i (p.state R i.val) from fun ho => ho.1 hf), one_mul]
      exact (hg.fresh _ _ hf).trans (Real.exp_le_exp.mpr hc)
    rw [flag_false (not_not.mpr (show p.omitted i (p.state R i.val) from ⟨hf,hr,hs⟩)), zero_mul]
    exact (Real.exp_pos _).le
  rw [flag_true (show ¬p.omitted i (p.state R i.val) from fun ho => hs ho.2.2), one_mul]
  by_cases h' : Live p.addr i (p.state R i.val)
  · have hn := (p.started_next i R).mpr (.inr h')
    rw [Trial.fee,Trial.fee,ite_eq_left hn,ite_eq_right hs,sub_zero]
    exact (hg.coarse _ _ h').trans_eq (by ring_nf)
  simp only [p.idle R i _ h',Fintype.expect_const]
  refine le_trans ?_ (Real.one_le_exp ((hg.budget _ _).trans hc))
  rw [p.before R _ i.isLt.le hs]
  exact hg.initial
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
