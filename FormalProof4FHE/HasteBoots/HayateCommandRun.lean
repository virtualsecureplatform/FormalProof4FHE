module
public import FormalProof4FHE.HasteBoots.HayateCommandStep

@[expose] public section
/-!
# Every run of the native command interpreter has an ordered history

The driver can branch on all earlier replies. The proof uses
the calls of the ordinary verifier, before the instrumentation
that accumulates challenge names or caches digests.
-/
namespace FormalProof4FHE.HasteBoots.HayateCommandRun

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateCommands (Driver Mode program verifier accept)
open HayateCommandStep (Valid safe)
open HayateFlow (Walk start)
open HayateCallList (asked)
open HayateByteDomain (D X)
open HayateClean (Work)
open HayateXofReader (run)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

variable {S Z B : Type} (m : ℕ) (p : Driver S) (app : Input)
    (fit : app.length < lengthLimit) (main : app ≠ HayateChildren.app)

def begin (z : Digest × S) : Option (Mode S) := some (.ready (start app z.1) z.2)

def setup (init : Z → Digest × S) : Z → Option (Mode S) := fun z => begin app (init z)

variable (w : World) (z : Digest × S) (steps : ℕ)

include fit main

theorem valid {u : Mode S} (h : run (verifier m p) w (begin app z) steps = some u) :
    Valid w (asked (verifier m p) w (begin app z) steps) u := by
  induction steps generalizing u with
  | zero =>
    change some (Mode.ready (start app z.1) z.2) = some u at h
    obtain rfl := Option.some.inj h
    exact Walk.begin app z.1 fit main
  | succ i ih =>
    let t := run (verifier m p) w (begin app z) i
    change (HayateReaderProgram.atStep (program m p) i t).execute w = some u at h
    rw [asked]
    cases e : t with
    | none =>
      rw [e] at h
      change none = some u at h
      contradiction
    | some r =>
      rw [e] at h
      unfold t at e
      rw [e]
      exact safe _ _ p i r (ih e) u h

theorem walk (n : ℕ) (verify : S → Prop)
    (pass : accept n verify (run (verifier m p) w (begin app z) steps)) :
    ∃ c, Walk w (asked (verifier m p) w (begin app z) steps) c ∧ c.draws = n := by
  cases e : run (verifier m p) w (begin app z) steps with
  | none => simp [e,accept] at pass
  | some t =>
    rw [e] at pass
    cases t with
    | pending => exact False.elim pass
    | ready c y => exact ⟨c,valid m p app fit main w z steps e,pass.1⟩

theorem ordered (a b : List Bool) (init : Work (D m) (X m) B → Digest × S)
    (verify : S → Prop) :
    HayateActual.Ordered a b (verifier m p) steps (setup app init)
      (accept (a.length + b.length) verify) := by
  apply HayateLedger.ordered
  intro t
  exact walk m p app fit main t.world (init t.z) steps _ verify t.pass

omit fit main in
theorem reads (n : ℕ) (init : Z → Digest × S) (verify : S → Prop) :
    HayateFinitePath.Reads (verifier m p) steps (setup app init) (accept n verify) :=
  HayateReaderProgram.reads _ _ _ _ (fun h => h)

end
end FormalProof4FHE.HasteBoots.HayateCommandRun
