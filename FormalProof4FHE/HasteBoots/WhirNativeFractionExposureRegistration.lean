module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposurePublic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureRegistration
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

open WhirNativeFractionExposureFirst (within)
open WhirNativeFractionActivationGuard (openSlot)
open WhirNativeFractionActivationIssue (preparation)
open WhirHonestNativePublic (Trusted)
open WhirConcreteV13Protocol (Pair Pads job plan)
open WhirConcreteV13Profile (config)

/-- Joint cost of the four setup commitments and subsequent preparation. -/
def slotRate : ENNReal := 1023 / 2^139

theorem atLeastProbe : 1 / 2^256 ≤ slotRate := by
  unfold slotRate
  exact (ENNReal.div_le_div_left
    (pow_le_pow_right₀ (by norm_num : (1 : ENNReal) ≤ 2) (by decide : 139 ≤ 256)) 1).trans
      (ENNReal.div_le_div_right (by norm_num) _)

theorem prepared (t : Trusted) (a : Pads) (p : Pair) (s : Salt) :
    (law.prod law) ((preparation t a p).failed s) ≤ slotRate := by
  simp only [preparation,measure_toMeasurable]
  refine (measure_mono ?_).trans
    (WhirNativeFractionVerifyJoint.jointRegistered t config (job a p) (plan a s))
  intro y fail
  exact ⟨Nat.zero_le _,fail⟩

theorem register (t : Trusted) (a : Pads) (p : Pair) (next : Reply → Schedule n)
    (k : ∀ val, within slotRate (next val)) : within slotRate (openSlot i t a p next) :=
  ⟨prepared t a p,k⟩

theorem read (fit : n ≤ 2^64) (msg : Input) (off len : ℕ) (next : Input → Schedule n)
    (k : ∀ val, within slotRate (next val)) :
    within slotRate (WhirNativeFractionActivationRead.raw fit msg off len next) := by
  unfold WhirNativeFractionActivationRead.raw
  split <;> exact fun _ => k _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureRegistration
