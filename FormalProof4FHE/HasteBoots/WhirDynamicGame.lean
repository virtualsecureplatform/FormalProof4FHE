module
public import FormalProof4FHE.HasteBoots.WhirDynamicVisible
public import FormalProof4FHE.HasteBoots.WhirDynamicBinding

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicGame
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

open WhirDynamicBinding (matchesPair)
open WhirDynamicVisible (Family read)

abbrev Entry := Option (Job × Salt × Public)
abbrev Registry (n : ℕ) := Fin n → Entry
abbrev Realization (n : ℕ) := Fin n → Slot

inductive Game (n : ℕ) where
  | stop
  | step (i : Fin n) (op : Op) (next : Reply → Game n)

variable (t : Trusted) (c : Context)

def decideReply (u : Slot) : Entry → Op → Reply
  | _, .query r tag p => bytes (value p (view (u.2 r) tag))
  | none, .register j _ => issued u.1 (packet t c j (u.2 u.1).1)
  | some _, .register _ _ => invalid
  | none, .submit _ => invalid
  | some (j,s,p), .submit a =>
    let v := decoder t c j p
    if matchesPair t j a then bit (value (check v.profile v.parse a) (u.2 s).2)
    else bit false

def advance : Entry → Op → Reply → Entry
  | none, .register j _, .inr (.inl (s,p)) => some (j,s,p.1)
  | e, _, _ => e

def emit (e : Entry) (op : Op) (f : Reply → Script) : Script :=
  match e,op with
  | some (j,_,_), .submit a =>
    if matchesPair t j a then .step op f else f (bit false)
  | _, _ => .step op f

variable {n : ℕ} (i : Fin n) (z : Realization n)

def project : Game n → Registry n → Script
  | .stop, _ => .stop
  | .step l op f, d =>
    let next := fun r => project (f r) (Function.update d l (advance (d l) op r))
    if l = i then emit t (d l) op next else next (decideReply t c (z l) (d l) op)

theorem independent (g : Game n) (d : Registry n) (u : Slot) :
    project t c i (Function.update z i u) g d = project t c i z g d := by
  induction g generalizing d with
  | stop => rfl
  | step l op f ih =>
    by_cases h : l = i
    · simp only [project,ite_eq_left h,ih]
    · simp only [project,ite_eq_right h,Function.update_of_ne h,ih]

theorem observed (e : Entry) (op : Op) :
    Seen (fun w : Realization n => decideReply t c (w i) e op) := by
  have m : Measurable (fun w : Realization n => w i) := measurable_pi_apply i
  cases op with
  | query r tag p =>
    exact WhirMultiObserve.map (read ((measurable_pi_apply r).comp m.snd) tag p)
      (fun x => bytes x.1)
  | register j _ =>
    cases e with
    | some => exact WhirMultiObserve.constant _
    | none =>
      exact WhirMultiObserve.bind (f := fun w : Realization n => (w i).1)
        (fun s => m.fst (measurableSet_singleton s))
        (g := fun s w => issued s (packet t c j ((w i).2 s).1))
        fun s => WhirMultiObserve.map (f := fun w : Realization n => packet t c j ((w i).2 s).1)
          (fun p => ((measurable_pi_apply s).comp m.snd).fst (WhirDynamicLocal.visible t c j p))
          (issued s)
  | submit a =>
    rcases e with _|⟨j,s,p⟩
    · exact WhirMultiObserve.constant _
    simp only [decideReply]
    split
    · let v := decoder t c j p
      exact WhirMultiObserve.map (read ((measurable_pi_apply s).comp m.snd) true
        (check v.profile v.parse a)) (fun x => bit x.1)
    · exact WhirMultiObserve.constant _

theorem family (g : Game n) (d : Registry n) :
    Family (fun w => project t c i w g d) := by
  induction g generalizing d with
  | stop => exact .stop
  | step l op f ih =>
    let next := fun r w => project t c i w (f r) (Function.update d l (advance (d l) op r))
    have sub : ∀ r, Family (next r) := fun r => ih r _
    by_cases h : l = i
    · simp only [project,ite_eq_left h]
      change Family (fun w => emit t (d l) op (fun r => next r w))
      generalize d l = e
      cases e <;> cases op <;> simp only [emit] <;> try exact .step _ next sub
      split
      · exact .step _ next sub
      · exact sub _
    · simp only [project,ite_eq_right h]
      exact .select (observed t c l (d l) op) next sub

end
end FormalProof4FHE.HasteBoots.WhirDynamicGame
