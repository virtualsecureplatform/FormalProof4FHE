import FormalProof4FHE.TFHE.PBSMoments

/-! Regression checks separating the ideal reference moments from the
allowances used for a second-moment bound. -/

open FormalProof4FHE.TFHE.PBSCheck

namespace FormalProof4FHETest.PBSMoments

open Reference

theorem python_switch : (switching python128).second = iks python128 := by
  decide +kernel

theorem python_cmux : (cmuxStep python128).variance = cmux python128 :=
  cmux_variance _ (by decide) (by decide)

theorem python_cmux_budget : (cmuxStep python128).second = cmuxMSE python128 :=
  cmux_second _ (by decide) (by decide)

/-- Ties in the 630 shared masks and the body produce a net bias of
-157 high units in the independent uniform-residual model. -/
theorem subset_bias : (switching tfhepp).mean = -157/2^32 := by
  decide +kernel

theorem subset_switch : iks tfhepp < (switching tfhepp).second ∧
    (switching tfhepp).second ≤ iksMSE tfhepp :=
  ⟨by decide +kernel, switching_mse tfhepp⟩

/-- This gap precedes the extra integer correction in BRModSwitch. -/
theorem discrete_address_gap :
    (addressDiscrete tfhepp).second - address tfhepp = 317 / (12 * 2^32) := by
  decide +kernel

example : (addressDiscrete tfhepp).second < addressMSE tfhepp := by decide +kernel
example : cmux tfhepp < cmuxMSE tfhepp := by decide +kernel

end FormalProof4FHETest.PBSMoments
