module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureLevels

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureReserve
open InputIndexedOracle MeasureTheory
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirDynamicScript (Salt Slot Bank Reply coins banks dist)
open WhirDynamicGame (Realization)
open WhirDynamicFiber (iid)
open WhirPooledAverage (mean)
open scoped Classical
noncomputable section

variable {n : ℕ}

open WhirNativeFractionActivationGame (Schedule Outcome Hazard View assess scan alert alarm)
variable (u : World) (z : Realization n) (i : Fin n)

open WhirNativeFractionExposureAllocation (price)
open WhirNativeFractionExposureRegistration (slotRate)
variable (W k : ℕ)

open WhirNativeFractionExposureExact (numerator risk rated)

variable {δH δR : ENNReal}

/-- A single integer test for any choice of reserve for both replacements. -/
theorem reserved (k p : ℕ) (reserve : δH + δR ≤ 1 / 2^p)
    (bits : (numerator n W * 2^p + 2^256) * 2^k ≤ 2^256 * 2^p) :
    risk n W + δH + δR ≤ 1 / 2^k := by
  rw [add_assoc]
  refine (add_le_add le_rfl reserve).trans ?_
  rw [risk, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,
    ENNReal.toReal_one]
  rw [div_add_div _ _ (by positivity) (by positivity),mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast bits

theorem single128 (single : n ≤ 1) (full : W < 2^128) (reserve : δH + δR ≤ 1 / 2^139) :
    risk n W + δH + δR ≤ 1 / 2^128 := by
  apply reserved W 128 139 reserve
  simp only [numerator]
  omega

theorem pair128 (pair : n ≤ 2) (limited : W ≤ 3 * 2^117 + 5)
    (reserve : δH + δR ≤ 1 / 2^140) :
    risk n W + δH + δR ≤ 1 / 2^128 := by
  apply reserved W 128 140 reserve
  simp only [numerator]
  omega

theorem many80 (slots : n ≤ 2^49) (full : W < 2^128) (reserve : δH + δR ≤ 1 / 2^91) :
    risk n W + δH + δR ≤ 1 / 2^80 := by
  apply reserved W 80 91 reserve
  simp only [numerator]
  omega

theorem modest80 (limited : W ≤ 2^50) (reserve : δH + δR ≤ 1 / 2^91) :
    risk n W + δH + δR ≤ 1 / 2^80 := by
  apply reserved W 80 91 reserve
  simp only [numerator]
  omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureReserve
