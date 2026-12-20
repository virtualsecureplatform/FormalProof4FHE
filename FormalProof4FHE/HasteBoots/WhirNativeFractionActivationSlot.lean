module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationFresh

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationSlot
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

open WhirNativeFractionActivationVisible (visible)
variable (g : Schedule n) (w : ℕ)

theorem alarmVisible {X : Type} [MeasurableSpace X] {f : X → Outcome}
    (m : Seen f) : MeasurableSet {x | (f x).alarm} := by
  apply branch m (fun s _ => s.alarm)
  intro s
  cases s <;> simp [Outcome.alarm]

theorem countVisible {X : Type} [MeasurableSpace X] {f : X → Outcome}
    (m : Seen f) : Measurable (fun x => (f x).count) :=
  measurable_to_countable fun _ => WhirMultiObserve.map m Outcome.count _

theorem perSlot :
    dist {v | alert u (Function.update z i v) i g w} ≤
      (w : ENNReal) / 2^256 +
      mean dist (fun v => (scan u (Function.update z i v) i g w).count) * (1 / 2^128) := by
  let f := fun v => scan u (Function.update z i v) i g w
  have m : Seen f := visible i measurable_const (by fun_prop) g w
  have sub : {v | alert u (Function.update z i v) i g w} ⊆
      {v | f v = .guessed} ∪ {v | f v = .missed} := by
    intro v
    change (f v).alarm → f v = .guessed ∨ f v = .missed
    cases f v <;> simp [Outcome.alarm]
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · unfold WhirDynamicScript.dist
    rw [← Measure.prod_swap,Measure.map_apply measurable_swap (m .guessed)]
    exact WhirDynamicFiber.sections banks coins _ (measurable_swap (m .guessed)) _
      (fun B => WhirNativeFractionActivationGuess.premature u z i B g w)
  · let D := fun v => (f v).count
    have md : Measurable D := countVisible m
    rw [← zero_add (mean dist D * _)]
    apply WhirPooledAverage.sections coins banks _ D (m .missed) md
    intro s
    rw [zero_add]
    exact WhirPooledFiber.fiber (law.prod law) s _ (fun B => D (s,B))
      (measurable_prodMk_left (m .missed)) (md.comp measurable_prodMk_left) _
      (fun B => WhirNativeFractionActivationFresh.first u z i s B g w)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationSlot
