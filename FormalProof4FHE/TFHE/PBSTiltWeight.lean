module
public import FormalProof4FHE.TFHE.PBSTiltForecast
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
variable (p : Trial) (w : Forecast)

def mass (R : RingTape) (k : ℕ) :=
  flag (p.clean R k) * Real.exp (total p w R k)

theorem mass_nonneg (R : RingTape) (k : ℕ) : 0 ≤ mass p w R k :=
  mul_nonneg (flag_nonneg _) (Real.exp_pos _).le

theorem resample (R : RingTape) (i : RoundIdx) (W : Block) :
    mass p w (Function.update R i W) (i.val+1) =
      mass p w R i.val * Real.exp (w.term i (p.state R i.val)) *
        flag (¬p.omitted i (p.state R i.val)) := by
  unfold mass
  rw [total_resample,Real.exp_add,p.clean_step]
  by_cases h : ¬p.omitted i (p.state R i.val)
  · rw [and_iff_left h, flag_true h, mul_one, mul_assoc]
  rw [flag_false h, flag_false (fun h' => h h'.2), zero_mul, mul_zero]
/-- A zero angle is deterministic once the low switch is fixed.
It consumes no randomness and preserves the old test. -/
theorem trivial_step (R : RingTape) (i : RoundIdx) (hr : angle p.addr i % 2048 = 0)
    (hz : ∀ u, w.term i u = 0) (g : Stored → ℝ) :
    (𝔼 W, mass p w (Function.update R i W) (i.val+1) *
      g (p.state (Function.update R i W) (i.val+1))) =
    mass p w R i.val * g (p.state R i.val) := by
  have hi : ¬Live p.addr i (p.state R i.val) := by
    rintro ⟨z,j,h⟩
    apply h
    rw [digits, diff_trivial _ _ _ hr]
    simp only [decompose, Pi.zero_apply]
    exact signedDigit_zero _ _ (by decide +kernel) _
  have hn : ¬p.omitted i (p.state R i.val) := fun h => h.2.1 hr
  simp only [resample,hz,flag_true hn, p.state_resample, p.idle R i _ hi, Real.exp_zero,
    mul_one, Fintype.expect_const]

theorem refresh_bound (R : RingTape) (i : RoundIdx) (hr : angle p.addr i % 2048 ≠ 0)
    {c : ℝ} {g : Stored → ℝ} (hg : p.Test c g) :
    (𝔼 W, mass p w (Function.update R i W) (i.val+1) *
      g (p.state (Function.update R i W) (i.val+1))) ≤
    mass p w R i.val * Real.exp (w.term i (p.state R i.val)) *
      Real.exp (c + (p.fee (i.val+1) - p.fee i.val)) := by
  simp only [resample, p.state_resample, ← Finset.mul_expect]
  rw [mul_assoc _ (flag _)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mass_nonneg p _ _ _) (Real.exp_pos _).le)
  have hc := le_add_of_nonneg_right (a := c) (sub_nonneg.mpr (p.fee_mono i.val))
  by_cases hs : p.started i.val
  · by_cases hf : Fine p.addr i (p.state R i.val)
    · rw [flag_true (show ¬p.omitted i (p.state R i.val) from fun ho => ho.1 hf), one_mul]
      exact (hg.fresh _ _ hf).trans (Real.exp_le_exp.mpr hc)
    rw [flag_false (not_not.mpr (show p.omitted i (p.state R i.val) from ⟨hf,hr,hs⟩)), zero_mul]
    exact (Real.exp_pos _).le
  rw [flag_true (show ¬p.omitted i (p.state R i.val) from fun ho => hs ho.2.2), one_mul]
  by_cases h : Live p.addr i (p.state R i.val)
  · have hn := (p.started_next i R).mpr (.inr h)
    rw [Trial.fee,Trial.fee, ite_eq_left hn, ite_eq_right hs, sub_zero]
    exact hg.coarse _ _ h
  simp only [p.idle R i _ h, Fintype.expect_const]
  rw [p.before R _ i.isLt.le hs]
  exact hg.start.trans (Real.one_le_exp (hg.cost.trans hc))


end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
