module
public import FormalProof4FHE.HasteBoots.WhirDynamicScript

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicProject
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
open WhirDynamicLocal (publish outage decoder)
open WhirDynamicScript
open WhirMultiInteraction (Budget)
open WhirMultiFeedback (check)
open WhirHonestStreamEightyPublic (correct)

variable (s : Salt) (z : Bank)

def compile : Script → Strategy
  | .stop => .stop
  | .step (.query r tag p) f =>
    if r = s then .query tag p fun x => compile (f (bytes x))
    else compile (f (bytes (value p (view (z r) tag))))
  | .step (.register _ _) f => compile (f invalid)
  | .step (.submit a) f => .submit a fun b => compile (f (bit b))

theorem simulation (x : Tape) (v : WhirMultiCompose.Verifier) (a : Script) (B : Budget) :
    after s (Function.update z s x) v a B ↔
      succeeds v.profile v.parse x (compile s z a) B := by
  induction a generalizing B with
  | stop => simp [after,compile,WhirMultiInteraction.succeeds]
  | step op f ih =>
    cases op with
    | query r tag p =>
      by_cases h : r = s
      · subst r
        simp only [after,compile,ite_true,Function.update_self,WhirMultiInteraction.succeeds,ih]
      · simp only [after,compile,ite_eq_right h,Function.update_of_ne h,ih]
    | register => simp only [after,compile,ih]
    | submit => simp only [after,compile,Function.update_self,WhirMultiInteraction.succeeds,ih]

def predicted (u : Slot) : Script → ℕ → Prop
  | .stop, _ => False
  | .step (.query r tag p) f, k =>
    0 < k ∧ (r = u.1 ∨ predicted u (f (bytes (value p (view (u.2 r) tag)))) (k-1))
  | .step (.submit _) f, k => predicted u (f invalid) k
  | .step (.register _ _) _, _ => False

theorem predict (a : Script) (k : ℕ) :
    coins {r | predicted (r,z) a k} ≤ (k : ENNReal) / 2^256 := by
  induction a generalizing k with
  | stop => simp [predicted]
  | step op f ih =>
    cases op with
    | submit => exact ih invalid k
    | register => simp [predicted]
    | query r tag p =>
      cases k with
      | zero => simp [predicted]
      | succ k =>
        let b := f (bytes (value p (view (z r) tag)))
        refine (measure_mono ?_).trans ((measure_union_le {r}
          {i | predicted (i,z) b k}).trans ((add_le_add (guess r).le (ih _ k)).trans ?_))
        · intro i h
          change predicted (i,z) (.step (.query r tag p) f) (k+1) at h
          rw [predicted] at h
          exact h.2.imp_left Eq.symm
        · rw [← ENNReal.add_div, Nat.cast_succ,add_comm]

variable (t : Trusted) (c : Context) (W : ℕ)

theorem clean (a : Script) (k : ℕ) :
    (law.prod law) {x | let u := (s,Function.update z s x); before t c u W a k ∧ ¬ predicted u a k} ≤
      ((W+2 : ℕ) : ENNReal) / 2^128 := by
  induction a generalizing k with
  | stop => simp [before]
  | step op f ih =>
    cases op with
    | submit => exact ih invalid k
    | query r tag p =>
      refine (measure_mono ?_).trans (ih (bytes (value p (view (z r) tag))) (k-1))
      rintro x ⟨hit,no⟩
      rw [before] at hit
      rw [predicted] at no
      have ne : r ≠ s := fun h => no ⟨hit.1,.inl h⟩
      have h := hit.2.resolve_left ne
      have g := fun a => no ⟨hit.1,Or.inr a⟩
      simp only [Function.update_of_ne ne] at h g
      exact ⟨h,g⟩
    | register j plan =>
      refine (measure_mono ?_).trans (WhirDynamicLocal.localRisk t c j (plan s)
        (fun p => compile s z (f (issued s p))) W)
      rintro x ⟨hit,_⟩
      simp only [before,Function.update_self,simulation] at hit
      exact hit

end
end FormalProof4FHE.HasteBoots.WhirDynamicProject
