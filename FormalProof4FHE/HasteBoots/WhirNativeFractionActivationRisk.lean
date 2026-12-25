module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationConserve

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationRisk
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
open WhirNativeFractionActivationSlot (perSlot countVisible alarmVisible)
variable (g : Schedule n) (w : ℕ)

theorem measured : MeasurableSet (alarm g w) := by
  rw [alarm,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i =>
    alarmVisible (visible i measurable_fst measurable_snd g w)

def exposure (n w : ℕ) := (n : ENNReal) * (w / 2^256) + w * (1 / 2^128)

theorem combine :
    iid dist n {z | ∃ k, alert u z k g w} ≤ exposure n w := by
  let D := fun i z => (scan u z i g w).count
  have m (j : Fin n) : Seen (fun z => scan u z j g w) := visible j measurable_const measurable_id g w
  have md (j : Fin n) : Measurable (D j) := countVisible (m j)
  have each (j) : iid dist n {z | alert u z j g w} ≤
      (w : ENNReal) / 2^256 + mean (iid dist n) (D j) * (1 / 2^128) :=
    WhirPooledFiber.affine dist j _ _ (alarmVisible (m j)) (md j) _ _
      (fun b => perSlot u b j g w)
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum (fun j _ => each j)).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ bot_le)
  unfold mean
  rw [← lintegral_finsetSum (f := fun j z => (D j z : ENNReal)) Finset.univ
    (fun j _ => (measurable_of_countable (fun k : ℕ => (k : ENNReal))).comp (md j))]
  refine (lintegral_mono (g := fun _ => (w : ENNReal)) ?_).trans (by simp)
  intro r
  change (∑ j, (D j r : ENNReal)) ≤ (w : ENNReal)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (WhirNativeFractionActivationConserve.conserved u r g w)

theorem joint : (law.prod (iid dist n)) (alarm g w) ≤ exposure n w :=
  WhirDynamicFiber.sections law _ _ (measured g w) _ (fun v => combine v g w)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationRisk
