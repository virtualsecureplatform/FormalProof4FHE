module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureFirst

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureSlot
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

theorem slotMiss (limits : within r g) :
    dist {v | scan u (Function.update z i v) i g w = .missed} ≤
      mean dist (fun v => (scan u (Function.update z i v) i g w).count) * r := by
  let f := fun v => scan u (Function.update z i v) i g w
  have m : Seen f := visible i measurable_const (by fun_prop) g w
  let count := fun v => (f v).count
  have md : Measurable count := countVisible m
  rw [← zero_add (_ * _)]
  apply WhirPooledAverage.sections coins banks _ count (m .missed) md
  intro s
  rw [zero_add]
  exact WhirPooledFiber.fiber (law.prod law) s _ (fun B => count (s,B))
    (measurable_prodMk_left (m .missed)) (md.comp measurable_prodMk_left) _
    (fun B => WhirNativeFractionExposureFirst.first u z i r s B g w limits)

theorem selected (limits : within r g) :
    D {z | scan u z i g w = .missed} ≤ mean D (Fees i) * r :=
  WhirPooledFiber.fiber dist i _ _ (visible i measurable_const measurable_id g w .missed)
    (countVisible (visible i measurable_const measurable_id g w)) _
    (fun z => slotMiss u z i g w r limits)

theorem alertPrice (limits : within r g) :
    D {z | alert u z i g w} ≤ mean D (Tests i) * (1 / 2^256) + mean D (Fees i) * r := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (WhirNativeFractionExposureAvg.targeted u i g w) (selected u i g w r limits)))
  intro v
  change (scan u v i g w).alarm →
    scan u v i g w = .guessed ∨ scan u v i g w = .missed
  cases scan u v i g w <;> simp [Outcome.alarm]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureSlot
