module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationGame

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationVisible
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

variable {X : Type} [MeasurableSpace X]

theorem decideSeen {P : X → Prop} [DecidablePred P] (ok : MeasurableSet {x | P x}) {A : Type}
    {f g : X → A} (yes : Seen f) (no : Seen g) :
    Seen (fun x => if P x then f x else g x) := by
  intro a
  have eq : {x | (if P x then f x else g x) = a} =
      {x | P x} ∩ {x | f x = a} ∪ {x | P x}ᶜ ∩ {x | g x = a} := by
    ext x
    by_cases test : P x <;> simp [test]
  rw [eq]
  exact (ok.inter (yes a)).union (ok.compl.inter (no a))

variable {src : X → World} {slots : X → Realization n} (ms : Measurable src)
    (mz : Measurable slots)

theorem freshRisk (h : Hazard) : MeasurableSet {x : Slot | x.2 x.1 ∈ h.failed x.1} := by
  have salt : Seen (fun x : Slot => x.1) :=
    fun s => measurable_fst (measurableSet_singleton s)
  exact branch salt (fun s x => x.2 s ∈ h.failed s)
    (fun s => ((measurable_pi_apply s).comp measurable_snd) (h.visible s))

include ms mz in
theorem visible (g : Schedule n) (w : ℕ) :
    Seen (fun x => scan (src x) (slots x) i g w) := by
  induction g generalizing w with
  | done => exact WhirMultiObserve.constant _
  | external q k ih =>
    simp only [scan]
    exact WhirMultiObserve.bind (f := fun x => q.read (src x)) (fun a => ms (q.seen a))
      (g := fun a x => scan (src x) (slots x) i (k a) w) (fun a => ih a w)
  | reveal j q k ih =>
    simp only [scan]
    by_cases eq : j = i
    · simp only [ite_eq_left eq]
      exact WhirMultiObserve.constant _
    · simp only [ite_eq_right eq]
      exact WhirMultiObserve.bind (f := fun x => q.read (slots x j))
        (fun a => ((measurable_pi_apply j).comp mz) (q.seen a))
        (g := fun a x => scan (src x) (slots x) i (k a) w) (fun a => ih a w)
  | probe j s q k ih =>
    cases w with
    | zero => exact WhirMultiObserve.constant _
    | succ w =>
      simp only [scan]
      have test : MeasurableSet {x | j = i ∧ s = (slots x i).1} := by
        by_cases eq : j = i
        · simp only [eq,true_and,eq_comm (a := s)]
          exact ((measurable_pi_apply i).comp mz).fst (measurableSet_singleton s)
        · simp [eq]
      have read : Measurable (fun x => (slots x j).2 s) := by fun_prop
      exact decideSeen test (WhirMultiObserve.constant _)
        (WhirMultiObserve.bind (f := fun x => q.read ((slots x j).2 s)) (fun a => read (q.seen a))
          (g := fun a x => scan (src x) (slots x) i (k a) w) (fun a => ih a w))
  | activate j h next ih =>
    cases w with
    | zero => exact WhirMultiObserve.constant _
    | succ w =>
      simp only [scan]
      by_cases eq : j = i
      · simp only [ite_eq_left eq,assess]
        exact decideSeen (P := fun x => (slots x i).2 (slots x i).1 ∈ h.failed (slots x i).1)
          (((measurable_pi_apply i).comp mz) (freshRisk h))
          (WhirMultiObserve.constant _) (WhirMultiObserve.constant _)
      · simp only [ite_eq_right eq]
        exact ih w

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationVisible
