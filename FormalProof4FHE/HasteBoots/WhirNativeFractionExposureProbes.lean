module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSaltRead

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureProbes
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

/-- Count probes at a particular index before its first activation or
disclosure. Continue through an equal salt just as through any other
query. This keeps the charge independent of the hidden salt at i when
the bank and all other slots are fixed. -/
def probes : Schedule n → ℕ → ℕ
  | .done,_ => 0
  | .external q k,w => probes (k (q.read u)) w
  | .reveal j q k,w => if j = i then 0 else probes (k (q.read (z j))) w
  | .probe ..,0 | .activate ..,0 => 0
  | .probe j s q k,w+1 =>
    (if j = i then 1 else 0) + probes (k (q.read ((z j).2 s))) w
  | .activate j _ next,w+1 => if j = i then 0 else probes next w

theorem observed (g : Schedule n) (w : ℕ) : Seen (fun z => probes u z i g w) := by
  induction g generalizing w with
  | done => exact WhirMultiObserve.constant _
  | external q k ih => exact ih (q.read u) w
  | reveal j q k ih =>
    simp only [probes]
    by_cases eq : j = i
    · simp only [ite_eq_left eq]
      exact WhirMultiObserve.constant _
    · simp only [ite_eq_right eq]
      have take : Measurable (fun z : Realization n => z j) := measurable_pi_apply j
      exact WhirMultiObserve.bind (f := fun z : Realization n => q.read (z j))
        (fun a => take (q.seen a))
        (g := fun a z => probes u z i (k a) w) (fun a => ih a w)
  | probe j s q k ih =>
    cases w with
    | zero => exact WhirMultiObserve.constant _
    | succ w =>
      have read : Measurable (fun z : Realization n => (z j).2 s) := by fun_prop
      simp only [probes]
      exact WhirMultiObserve.map
        (WhirMultiObserve.bind (f := fun z : Realization n => q.read ((z j).2 s))
          (fun a => read (q.seen a))
          (g := fun a z => probes u z i (k a) w) (fun a => ih a w))
        (fun a => (if j = i then 1 else 0) + a)
  | activate j h next ih =>
    cases w with
    | zero => exact WhirMultiObserve.constant _
    | succ w =>
      by_cases eq : j = i
      · simp only [probes,ite_eq_left eq]
        exact WhirMultiObserve.constant _
      · simp only [probes,ite_eq_right eq]
        exact ih w

theorem measured (g : Schedule n) (w : ℕ) :
    Measurable (fun z => probes u z i g w) :=
  measurable_to_countable fun _ => observed u i g w _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureProbes
