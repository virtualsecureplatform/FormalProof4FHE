module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureSum

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureFirst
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

open WhirNativeFractionActivationFresh (fee)
variable (r : ENNReal)

/-- A uniform upper bound for the selected preparation at each
activation, before observing the hidden salt. -/
def within : Schedule n → Prop
  | .done => True
  | .external _ k | .reveal _ _ k | .probe _ _ _ k => ∀ a, within (k a)
  | .activate _ h next => (∀ s, (law.prod law) (h.failed s) ≤ r) ∧ within next

theorem usual (g : Schedule n) : within (1 / 2^128) g := by
  induction g with
  | done => trivial
  | external _ _ ih | reveal _ _ _ ih | probe _ _ _ _ ih => exact ih
  | activate _ h _ ih => exact ⟨h.rate,ih⟩

variable (s : Salt) (B : Bank)
local notation "Vary" => fun t : Tape => Function.update z i (s,Function.update B s t)
local notation "Prior" => law.prod law

theorem first (g : Schedule n) (w : ℕ) (a : within r g) :
    Prior {r | scan u ((Vary) r) i g w = .missed} ≤
      mean Prior (fun r => (scan u ((Vary) r) i g w).count) * r := by
  induction g generalizing w with
  | done => simp [scan]
  | external q k ih => exact ih (q.read u) w (a _)
  | reveal j q k ih =>
    by_cases eq : j = i
    · simp [scan,eq]
    · simp only [scan,ite_eq_right eq,Function.update_of_ne eq]
      exact ih _ w (a _)
  | activate j h next ih =>
    cases w with
    | zero => simp [scan]
    | succ w =>
      by_cases eq : j = i
      · simp only [scan,ite_eq_left eq,Function.update_self,fee]
        have eq1 : mean Prior (fun _ => 1) = 1 := by simp [mean]
        rw [eq1,one_mul]
        refine (measure_mono ?_).trans (a.1 s)
        intro r test
        simp only [Set.mem_ofPred_eq,assess,Function.update_self] at test
        split at test
        · assumption
        · contradiction
      · simp only [scan,ite_eq_right eq]
        exact ih w a.2
  | probe j t q k ih =>
    cases w with
    | zero => simp [scan]
    | succ w =>
      by_cases eq : j = i
      · subst j
        by_cases key : t = s
        · simp [scan,key]
        · simp only [scan,Function.update_self,key,and_false,↓reduceIte,Function.update_of_ne key]
          exact ih _ w (a _)
      · simp only [scan,eq,false_and,↓reduceIte,Function.update_of_ne eq]
        exact ih _ w (a _)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureFirst
