module
public import FormalProof4FHE.HasteBoots.HayateJointEngineSeed

@[expose] public section
/-! Relate a normal Rust return to the authentication
digest, final cursor and the two updated transcripts. Rejection
or an absent joint return cannot give a successful outer return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

namespace Context
variable (c : Context p)

variable (b : c.Process)

def returned (d : Digest) (t : Cursor) : Record :=
  .returned t (b.closed d).1 (b.closed d).2

theorem finish_step (d : Digest) (t : Cursor) (out : Record) :
    c.machine.agrees (c.afterVerify b (.present (bytes64 d)) (.verified t))
      .absent out (c.returned b d t = out) := by
  have flow := Deferred.finish c.service (Record.verified t) c.ready.parent
    (c.here b.child) (bytes64 d)
  have step := flow.pass (y := (Cell.absent,Cell.custom (.parent (b.closed d).1),
    c.returned b d t)) (by exact c.close_eq c.after b.child d t (b.seed_profile b.data))
  exact step.agree (finish_ok c.service (c.returned b d t) out)

def completed (h : c.Dimensions) (out : Record) :=
  ∃ d t, c.run (c.adapt h b.beforeSeed b.supplied).claim = some (d,t) ∧
    c.returned b d t = out

theorem verified_step (h : c.Dimensions) (out : Record) :
    c.machine.agrees (c.verifyAt b) .absent out (c.completed b h out) := by
  have flow := c.verify_step b h
  unfold verified at flow
  cases e : c.run (c.adapt h b.beforeSeed b.supplied).claim with
  | none =>
    rw [e] at flow
    have step := flow.pass (y := (Cell.absent,Record.seeded b.beforeSeed b.supplied)) rfl
    apply (step.agree (rejected c.service _ c.ready.parent (c.here b.child) out)).change
    simp [completed,e]
  | some val =>
    obtain ⟨d,t⟩ := val
    rw [e] at flow
    have step := flow.pass (y := (Cell.present (bytes64 d),Record.verified t)) rfl
    apply (step.agree (c.finish_step b d t out)).change
    simp [completed,e,eq_comm]

def successful (h : c.Dimensions) (out : Record) :=
  c.matchesSum b.g b.h (c.played b) ∧ c.completed b h out

theorem checked (h : c.Dimensions) (ok : c.lengths) (out : Record) :
    c.machine.agrees (c.atWeights b.g b.h (c.played b)) .absent out (c.successful b h out) := by
  exact c.passed_guard (c.terminal_guard b.g b.h _ ok)
    (fun _ => (c.seed_step b).agree (c.verified_step b h out))

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
