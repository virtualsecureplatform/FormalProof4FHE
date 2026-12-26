module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureRegistration

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureExact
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

/-- Exact numerator over the 256-bit salt space. The first argument
counts registry slots. W is the full prepaid remote allowance. -/
def numerator (n W : ℕ) :=
  let w := W/2
  let k := min n w
  w-k + k * (1023 * 2^117)

def risk (n W : ℕ) := (numerator n W : ENNReal) / 2^256

theorem slotDenominator : slotRate = ((1023 * 2^117 : ℕ) : ENNReal) / 2^256 := by
  unfold slotRate
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  norm_num

theorem exactPrice : price n (W/2) slotRate = risk n W := by
  unfold price risk numerator
  rw [slotDenominator,Nat.cast_add,Nat.cast_mul,ENNReal.add_div]
  simp only [← mul_div_assoc,mul_one,Nat.cast_mul]

theorem rated (k : ℕ) (test : numerator n W * 2^k ≤ 2^256) :
    risk n W ≤ 1 / 2^k := by
  rw [risk, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,
    ENNReal.toReal_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast test

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureExact
