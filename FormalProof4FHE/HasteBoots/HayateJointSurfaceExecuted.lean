module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDispatch

@[expose] public section
/-! Lift projected verification to both trait methods on the field, transcript, and proof encodings used by the PBS reader. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateSwitch.Source HayateRustUllbc
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace Caller
open NativeBatch.Engine
open NativeTranscript (Transcript)
open Wire.Replay (Cursor)
open HayateRustGroups (Packed)
namespace Raw
variable {r : ℕ} {p : HayateReadRows.Plan r} (c : Context p)

def maps : Option ArrayView := if c.u.explicit then some c.layout else none

theorem maps_arg : supplied (maps c) = c.job.supplied := by
  change supplied (maps c) = c.suggested
  rw [maps,Context.suggested]
  split <;> rfl

theorem entry_eq :
    inner c.job c.parentAt .initial (maps c) = c.entry := by
  rw [inner,maps_arg]
  rfl

def method (out : Option Packed) :=
  wrapper (Deferred.program (c.source out)) (maps c)

def invocation := frame c.job c.parentAt .initial (maps c)

def call (out : Option Packed) (t : Cursor) (s y : Transcript) :=
  (method c out).attempts (invocation c) (fun _ => .empty) .absent (.returned t s y)

theorem call_iff (out : Option Packed) (t : Cursor) (s y : Transcript) :
    call c out t s y ↔ c.execute out t s y := by
  have h := forward (Deferred.program (c.source out)) c.job c.parentAt .initial
    (maps c) .absent (.returned t s y) (fun _ => .empty)
  rw [entry_eq] at h
  exact h

theorem transcript (out : Option Packed) (t : Cursor) (s y : Transcript)
    (pass : call c out t s y) :
    let m := (method c out).atSite (invocation c) (fun _ => .empty) 1
    m.slots 320 = .custom (.parent s) ∧ m.slots 0 = .absent ∧
      m.state = .returned t s y := by
  apply parent_write (Deferred.program (c.source out)) c.job c.parentAt .initial (maps c)
  rw [entry_eq,Code.normal_iff]
  exact (call_iff c out t s y).mp pass

def executed (t : Cursor) (s y : Transcript) :=
  c.Prepared ∧ ∃ out, c.Reply out ∧ call c out t s y

theorem executed_iff (t : Cursor) (s y : Transcript) :
    executed c t s y ↔ c.executed t s y := by
  simp only [executed,Context.executed,call_iff]

theorem lifted_layout :
    liftCode.normal (atArg c.job.params) =
      some (if p.layout.lift then .present (.word 8) else .absent,()) := by
  split
  next on =>
    refine lifted_rows _ (fun i => if i = 1 then .word 3 else liftFields i) ?_
    change NativeBatch.Engine.inner p = _
    rw [NativeBatch.Engine.inner,ite_eq_left on]
    rfl
  next off =>
    refine plain_rows _ NativeBatch.Engine.empty ?_
    change NativeBatch.Engine.inner p = _
    rw [NativeBatch.Engine.inner,ite_eq_right off]
    rfl

theorem stored :
    (leaf storedContext).normal (atArg c.job.params) =
      some (Deferred.ok (bytes64 c.u.ctx),()) := context_read c.job

end Raw

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
