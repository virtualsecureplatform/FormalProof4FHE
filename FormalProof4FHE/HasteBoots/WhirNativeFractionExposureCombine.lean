module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureAllocation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureCombine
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

open WhirNativeFractionExposureProbes (probes measured)
open WhirNativeFractionExposureFirst (within)
open WhirNativeFractionActivationVisible (visible)
open WhirNativeFractionActivationSlot (countVisible)
variable (g : Schedule n) (w : ℕ) (r : ENNReal)
local notation "D" => iid dist n
local notation "Fees" => (fun j z => Outcome.count (scan u z j g w))
local notation "Tests" => (fun j z => probes u z j g w)

open WhirNativeFractionExposureAllocation (price feasible)

def bill (z : Realization n) :=
  (Tests i z : ENNReal) * (1 / 2^256) + (Fees i z : ENNReal) * r

theorem billComponents :
    Measurable (fun z => (Tests i z : ENNReal)) ∧
    Measurable (fun z => (Fees i z : ENNReal)) := by
  have cast := measurable_of_countable (fun a : ℕ => (a : ENNReal))
  exact ⟨cast.comp (measured u i g w),
    cast.comp (countVisible (visible i measurable_const measurable_id g w))⟩

theorem billMeasurable : Measurable (bill u i g w r) := by
  obtain ⟨p,a⟩ := billComponents u i g w
  exact (p.mul_const _).add (a.mul_const _)

theorem averaged (limits : within r g) :
    D {z | alert u z i g w} ≤ ∫⁻ z, bill u i g w r z ∂D := by
  obtain ⟨p,a⟩ := billComponents u i g w
  unfold bill
  rw [lintegral_add_left (p.mul_const _),lintegral_mul_const _ p,lintegral_mul_const _ a]
  exact WhirNativeFractionExposureSlot.alertPrice u i g w r limits

theorem combine (lo : 1 / 2^256 ≤ r) (limits : within r g) :
    D {z | ∃ i, alert u z i g w} ≤ price n w r := by
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun i _ => averaged u i g w r limits).trans ?_)
  rw [← lintegral_finsetSum (f := fun i => bill u i g w r)
    Finset.univ (fun i _ => billMeasurable u i g w r)]
  exact (lintegral_mono (g := fun _ => price n w r) (fun z =>
    feasible u z g w r lo)).trans (by simp)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureCombine
