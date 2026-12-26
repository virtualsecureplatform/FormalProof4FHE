module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationIssue

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationGuard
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

open WhirNativeFractionActivationIssue (preparation ready issuance)
open WhirHonestNativePublic (Trusted)
open WhirConcreteV13Protocol (Pair Pads)

theorem earlier (g : Schedule n) {w k : ℕ} (le : k ≤ w)
    (ok : ¬ alert u z i g w) : ¬ alert u z i g k := by
  unfold alert at *
  induction g generalizing w k with
  | done => exact id
  | external q t ih => exact ih (q.read u) le ok
  | reveal j q t ih =>
    by_cases eq : j = i
    · simp [scan,eq,Outcome.alarm]
    · simp only [scan,ite_eq_right eq] at ok ⊢
      exact ih _ le ok
  | probe j s q t ih =>
    cases k with
    | zero => exact id
    | succ k =>
      cases w with
      | zero => omega
      | succ w =>
        by_cases hit : j = i ∧ s = (z i).1
        · rw [scan,ite_eq_left hit] at ok
          exact (ok trivial).elim
        · simp only [scan,ite_eq_right hit] at ok ⊢
          exact ih _ (Nat.le_of_succ_le_succ le) ok
  | activate j h next ih =>
    cases k with
    | zero => exact id
    | succ k =>
      cases w with
      | zero => omega
      | succ w =>
        by_cases eq : j = i
        · simp only [scan,ite_eq_left eq] at ok ⊢
          exact ok
        · simp only [scan,ite_eq_right eq] at ok ⊢
          exact ih (Nat.le_of_succ_le_succ le) ok

def safe (free : Fin n → Prop) (g : Schedule n) (w : ℕ) :=
  ∀ j, free j → ¬ alert u z j g w

variable {free : Fin n → Prop} {w k : ℕ} {g : Schedule n}
theorem reduce (ok : safe u z free g w) (le : k ≤ w) :
    safe u z free g k := fun j unused => earlier u z j g le (ok j unused)

theorem lookup (q : View Slot) (next : Reply → Schedule n)
    (bound : ¬ free i) (ok : safe u z free (.reveal i q next) w) :
    safe u z free (next (q.read (z i))) w := by
  intro j unused
  have ne : i ≠ j := fun eq => bound (eq.symm ▸ unused)
  simpa only [alert,scan,ite_eq_right ne] using ok j unused

def openSlot (t : Trusted) (a : Pads) (p : Pair) (next : Reply → Schedule n) :=
  Schedule.activate i (preparation t a p) (.reveal i (issuance t a p) next)

theorem activated (t : Trusted) (a : Pads) (p : Pair) (next : Reply → Schedule n)
    (empty : free i) (ok : safe u z free (openSlot i t a p next) (w+1)) :
    ready t a p (z i).1 ((z i).2 (z i).1) ∧
      safe u z (fun j => free j ∧ i ≠ j)
        (next ((issuance t a p).read (z i))) w := by
  constructor
  · apply WhirNativeFractionActivationIssue.delivered
    simpa only [alert,openSlot,scan,↓reduceIte] using ok i empty
  · rintro j ⟨unused,ne⟩
    simpa only [alert,openSlot,scan,ite_eq_right ne] using ok j unused

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationGuard
