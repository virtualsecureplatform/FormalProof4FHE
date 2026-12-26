module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationSlot

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationConserve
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

/-- Count only first activations reached before a correct guess.
The sum is charged on each realization, even for adaptive indices. -/
theorem conserved (g : Schedule n) (w : ℕ) :
    ∑ j, (scan u z j g w).count ≤ w := by
  induction g generalizing w with
  | done => simp [scan,Outcome.count]
  | external q k ih => exact ih _ w
  | reveal j q k ih =>
    refine le_trans (Finset.sum_le_sum ?_) (ih (q.read (z j)) w)
    intro r _
    rw [scan]
    split
    · exact Nat.zero_le _
    · exact le_rfl
  | probe j s q k ih =>
    cases w with
    | zero => simp [scan,Outcome.count]
    | succ w =>
      refine le_trans (Finset.sum_le_sum ?_) ((ih (q.read ((z j).2 s)) w).trans (Nat.le_succ _))
      intro r _
      rw [scan]
      split
      · exact Nat.zero_le _
      · exact le_rfl
  | activate j h next ih =>
    cases w with
    | zero => simp [scan,Outcome.count]
    | succ w =>
      have add : ∑ i : Fin n, (if j = i then 1 else 0 : ℕ) = 1 := by simp
      calc
        _ ≤ ∑ r, ((scan u z r next w).count + (if j = r then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro r _
          rw [scan]
          by_cases eq : j = r
          · rw [ite_eq_left eq,ite_eq_left eq,WhirNativeFractionActivationFresh.fee]
            exact Nat.le_add_left _ _
          · rw [ite_eq_right eq,ite_eq_right eq,Nat.add_zero]
        _ ≤ _ := by rw [Finset.sum_add_distrib,add];exact Nat.add_le_add (ih w) le_rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationConserve
