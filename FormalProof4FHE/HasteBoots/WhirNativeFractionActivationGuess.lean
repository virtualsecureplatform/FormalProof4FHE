module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationVisible

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationGuess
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

open WhirDynamicScript (guess)
variable (B : Bank)
local notation "With" => fun r : Salt => Function.update z i (r,B)

/-- All unrevealed responses at the target depend on the queried salt
and bank, never on the independently selected hidden salt. -/
theorem premature (g : Schedule n) (w : ℕ) :
    coins {r | scan u ((With) r) i g w = .guessed} ≤ (w : ENNReal) / 2^256 := by
  induction g generalizing w with
  | done => simp [scan]
  | external q k ih => exact ih (q.read u) w
  | reveal j q k ih =>
    by_cases eq : j = i
    · simp [scan,eq]
    · simp only [scan,ite_eq_right eq,Function.update_of_ne eq]
      exact ih _ w
  | activate j h next ih =>
    cases w with
    | zero => simp [scan]
    | succ w =>
      by_cases eq : j = i
      · simp only [scan,ite_eq_left eq]
        have none : ∀ e : Slot, assess h e ≠ Outcome.guessed := by
          intro e
          unfold assess
          split <;> simp
        simp [none]
      · simp only [scan,ite_eq_right eq]
        exact (ih w).trans (ENNReal.div_le_div_right (by exact_mod_cast Nat.le_succ w) _)
  | probe j s q k ih =>
    cases w with
    | zero => simp [scan]
    | succ w =>
      by_cases eq : j = i
      · subst j
        let tail := k (q.read (B s))
        refine (measure_mono ?_).trans ((measure_union_le {s}
          {r | scan u ((With) r) i tail w = .guessed}).trans
            ((add_le_add (guess s).le (ih _ w)).trans ?_))
        · intro r hit
          by_cases same : s = r
          · exact Or.inl same.symm
          · right
            simp only [Set.mem_ofPred_eq,scan,Function.update_self,same,and_false,↓reduceIte] at hit
            exact hit
        · rw [← ENNReal.add_div,Nat.cast_succ,add_comm]
      · simp only [scan,eq,false_and,↓reduceIte,Function.update_of_ne eq]
        exact (ih _ w).trans (ENNReal.div_le_div_right (by exact_mod_cast Nat.le_succ w) _)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationGuess
