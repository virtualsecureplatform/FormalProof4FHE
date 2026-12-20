module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureAvg

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureSum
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

open WhirNativeFractionExposureProbes (probes)

def spent (g : Schedule n) (w : ℕ) := probes u z i g w + (scan u z i g w).count

theorem payOne (cost : Fin n → ℕ) (j : Fin n) :
    ∑ i, (cost i + (if j = i then 1 else 0)) = ∑ i, cost i + 1 := by
  rw [Finset.sum_add_distrib]
  simp

/-- Along any adaptive path, a probe uses one ticket at its selected
index. Each first activation uses a different ticket. -/
theorem conserved (g : Schedule n) (w : ℕ) :
    ∑ i, spent u z i g w ≤ w := by
  induction g generalizing w with
  | done => simp [spent,probes,scan,Outcome.count]
  | external q k ih => exact ih (q.read u) w
  | reveal j q k ih =>
    refine le_trans (Finset.sum_le_sum ?_) (ih (q.read (z j)) w)
    intro r _
    by_cases eq : j = r
    · simp [spent,probes,scan,eq,Outcome.count]
    · simp [spent,probes,scan,eq]
  | probe j s q k ih =>
    cases w with
    | zero => simp [spent,probes,scan,Outcome.count]
    | succ w =>
      have le := Nat.add_le_add (ih (q.read ((z j).2 s)) w) (le_refl 1)
      rw [← payOne _ j] at le
      refine le_trans (Finset.sum_le_sum ?_) le
      intro r _
      unfold spent
      rw [probes,scan]
      by_cases hit : j = r ∧ s = (z r).1
      · rw [ite_eq_left hit]
        have zero : Outcome.guessed.count = 0 := rfl
        omega
      · rw [ite_eq_right hit]
        omega
  | activate j h next ih =>
    cases w with
    | zero => simp [spent,probes,scan,Outcome.count]
    | succ w =>
      have le := Nat.add_le_add (ih w) (le_refl 1)
      rw [← payOne _ j] at le
      refine le_trans (Finset.sum_le_sum ?_) le
      intro r _
      by_cases eq : j = r
      · simp [spent,probes,scan,eq,WhirNativeFractionActivationFresh.fee]
      · simp [spent,probes,scan,eq]

theorem capacity (g : Schedule n) (w : ℕ) :
    ∑ i, probes u z i g w + ∑ i, (scan u z i g w).count ≤ w ∧
    ∑ i, (scan u z i g w).count ≤ n := by
  have le := conserved u z g w
  simp only [spent,Finset.sum_add_distrib] at le
  refine ⟨le,?_⟩
  calc
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun j _ => by
      cases scan u z j g w <;> decide
    _ = _ := by simp

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureSum
