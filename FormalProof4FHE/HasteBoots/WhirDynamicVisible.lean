module
public import FormalProof4FHE.HasteBoots.WhirDynamicProject

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicVisible
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section
open WhirDynamicLocal (publish outage decoder packet Packet)
open WhirDynamicScript
open WhirMultiInteraction (Budget)
open WhirMultiFeedback (check)
open WhirHonestStreamEightyPublic (correct)

open WhirDynamicProject (predicted)
variable {Ω : Type} [MeasurableSpace Ω]

inductive Family : (Ω → Script) → Prop where
  | stop : Family (fun _ => .stop)
  | step (op : Op) (f : Reply → Ω → Script) (h : ∀ r, Family (f r)) :
      Family (fun w => .step op fun r => f r w)
  | select {A : Type} [Countable A] {g : Ω → A} (obs : Seen g)
      (f : A → Ω → Script) (h : ∀ r, Family (f r)) :
      Family (fun w => f (g w) w)

theorem fixed (a : Script) : Family (fun _ : Ω => a) := by
  induction a with
  | stop => exact .stop
  | step op f ih => exact .step op (fun r _ => f r) ih

theorem read {u : Ω → Tape} (m : Measurable u) (tag : Bool) {A : Type} (p : Program A) :
    Seen (fun w => (value p (view (u w) tag),cost p (view (u w) tag))) := by
  cases tag
  · exact fun a => m (WhirMultiRead.setup p a)
  · exact fun a => m (WhirMultiRead.online p a)

variable {z : Ω → Bank} (mz : Measurable z) (s : Salt) {a : Ω → Script}
include mz in
theorem later (v : WhirMultiCompose.Verifier) (h : Family a) (B : Budget) :
    MeasurableSet {w | after s (z w) v (a w) B} := by
  induction h generalizing B with
  | stop => simp [after]
  | select obs f _ ih =>
    exact branch obs (fun r w => after s (z w) v (f r w) B) fun r => ih r B
  | step op f _ ih =>
    cases op with
    | register => exact ih invalid B
    | query r tag p =>
      exact branch (read ((measurable_pi_apply r).comp mz) tag p)
        (fun x w => after s (z w) v (f (bytes x.1) w)
          (if r = s then fun q k n => B (x.2 + q) k n else B)) (fun _ => ih _ _)
    | submit req =>
      refine branch (read ((measurable_pi_apply s).comp mz) true (check v.profile v.parse req))
        (fun x w => if x.1 = true ∧ ¬ correct req.table then B 0 x.2 1
          else after s (z w) v (f (bit x.1) w) (fun q k n => B q (x.2+k) (n+1))) ?_
      intro x
      split
      · by_cases h : B 0 x.2 1 <;> simp [h]
      · exact ih _ _

variable (t : Trusted) (c : Context) (W : ℕ)
include mz in
theorem early (h : Family a) (k : ℕ) :
    MeasurableSet {w | before t c (s,z w) W (a w) k} ∧
    MeasurableSet {w | predicted (s,z w) (a w) k} := by
  induction h generalizing k with
  | stop => simp [before,predicted]
  | select obs f _ ih =>
    exact ⟨branch obs (fun r w => before t c (s,z w) W (f r w) k) (fun r => (ih r k).1),
      branch obs (fun r w => predicted (s,z w) (f r w) k) (fun r => (ih r k).2)⟩
  | step op f sub ih =>
    cases op with
    | submit => exact ih invalid k
    | query r tag p =>
      have m := read ((measurable_pi_apply r).comp mz) tag p
      by_cases pos : 0 < k
      · by_cases eq : r = s
        · simp [before,predicted,pos,eq]
        simp only [before,predicted,pos,true_and,eq,false_or]
        exact ⟨branch m (fun x w => before t c (s,z w) W (f (bytes x.1) w) (k-1))
          (fun x => (ih _ _).1),branch m (fun x w => predicted (s,z w) (f (bytes x.1) w) (k-1))
          (fun x => (ih _ _).2)⟩
      · simp [before,predicted,pos]
    | register j plan =>
      refine ⟨?_,by simp [predicted]⟩
      have ms := (measurable_pi_apply s).comp mz
      refine branch (f := fun w => packet t c j (z w s).1)
        (fun p => ms.fst (WhirDynamicLocal.visible t c j p))
        (fun p w => outage t c j p.1 (plan s p) (z w s).2 ∨
          after s (z w) (decoder t c j p.1) (f (issued s p) w) (work W)) ?_
      intro p
      refine MeasurableSet.union (s₁ := {w | outage t c j p.1 (plan s p) (z w s).2}) ?_
        (later mz s (decoder t c j p.1) (sub (issued s p)) (work W))
      unfold outage
      by_cases ok : good t j.x j.y p.1
      · simp only [ok,not_true_eq_false,false_or]
        exact ms.snd (measurableSet_toMeasurable law _)
      · simp [ok]

end
end FormalProof4FHE.HasteBoots.WhirDynamicVisible
