module
public import FormalProof4FHE.HasteBoots.HayateRustRecognized
public import FormalProof4FHE.HasteBoots.HayateRustEnvelope

@[expose] public section
/-!
# One verifier event over all recognized branches
-/
namespace FormalProof4FHE.HasteBoots.HayateRustMenu

open InputIndexedOracle (World)
open HayateByteDomain (D X right)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateRustSelector (Detector)
open HayateRustScreen (Branch)
open HayateRustRecognized (Ready)
open HayateRustEnvelope (Bounded Event)
open HayateRustPrices (error)
open HayateFiniteRead (Finishes)
open HayateXofReader (Verifier run)
open HayateFull (loss)
open HayateJournal (tape)
open HayateProfiles (Tape)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {J S B : Type} {m l : ℕ}
    (tag : Detector (D m) J) (idx : J)
    (v : Verifier m S) (steps : ℕ) (init : Work (D m) (X m) B → S)
/-- The witness for the failing branch is a predicate on the recorded
output. The event being bounded can quantify over arbitrary Rust values. -/
def Supported (e : Event m B) :=
  ∃ check : S → Prop,
    (∀ w x, e w x → check (run v w (init x) steps)) ∧
    Finishes v steps init check (fun _ => ()) ∧ Ready tag idx v steps init check

variable {tag idx v steps init} {e f : Event m B}

theorem Supported.mono (h : Supported tag idx v steps init e)
    (sub : ∀ w x, f w x → e w x) : Supported tag idx v steps init f := by
  obtain ⟨check,cover,ready⟩ := h
  exact ⟨check,fun w x a => cover w x (sub w x a),ready⟩

def noRequests (A V : Type) [DecidableEq A] : HayateRustPanel.Panel A Tape V where
  bill := []
  tests := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  fits := by simp [HayateHalting.Fits]

def silent (tag : Detector (D m) J) (idx : J) : Branch (right m) tag S idx where
  main := noRequests _ _
  key := noRequests _ _
  check _ _ := False
  covers _ _ _ h := h.elim

theorem empty (none : ∀ w x, ¬ e w x) : Supported tag idx v steps init e :=
  ⟨fun _ => False,fun w x h => none w x h,fun _ _ h => h.elim,
    silent tag idx,fun _ _ _ h => h⟩

variable [Fintype J] [Nonempty J] [Fintype B] [DecidableEq B]
    {tests : J → Event m B} {q : ℕ}

theorem bound (p : Circuit m l B) (domain : 34 ≤ m)
    (budget : q ≤ 2^64) (cap : steps ≤ 2^40) (size : Fintype.card J ≤ 2048)
    (supported : ∀ j, Supported tag j v steps init (tests j)) :
    Bounded p q (error q steps) (fun w x => ∃ j, tests j w x) := by
  unfold Supported Ready at supported
  choose ok sub finite term recognized using supported
  let accept := fun s => ∃ j, ok j s
  let pick := fun s => if h : accept s then h.choose else Classical.arbitrary J
  have known (s : S) (h : accept s) : ok (pick s) s := by
    rw [show pick s = h.choose by simp only [pick,dite_eq_left h]]
    exact h.choose_spec
  have finish : Finishes v steps init accept (fun _ => ()) := by
    rintro w z _ ⟨j,h⟩
    obtain ⟨n,r⟩ := finite j w z h
    exact ⟨n,fun y eq => ⟨⟨j,(r y eq).1⟩,rfl⟩⟩
  let claim := fun _ : S => ()
  let bad := fun _ : Unit => True
  refine ⟨loss v steps init accept claim bad,?_,
    HayateFiniteRead.witnessed _ _ _ _ _ finish bad,?_⟩
  · rintro w x ⟨j,h⟩
    exact ⟨⟨j,sub j w x h⟩,trivial⟩
  apply HayateFull.bound v steps p q init accept claim bad finish
  intro w c
  refine HayateRustAdaptive.measured pick tag term _ steps init _ domain c budget cap size ?_
  intro y x h
  exact recognized _ w y x (known _ h.1)
end
end FormalProof4FHE.HasteBoots.HayateRustMenu
