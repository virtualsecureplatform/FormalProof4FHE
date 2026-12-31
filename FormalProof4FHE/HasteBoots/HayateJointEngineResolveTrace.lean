module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveCalls

@[expose] public section
/-! Allow an arbitrary result from the shared Rust allocation helper. Successful executions force every output cell, and failed allocations cannot lead to an accepted proof. -/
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

open HayateRustGroups (Packed Prefix)
open Resolution.Outer (Args)
namespace Context
variable (c : Context p)

structure Reply (out : Option Packed) : Prop where
  complete : ∀ gs, out = some gs →
    c.pf.directory.trees.val.length = p.count ∧
    c.pf.directory.slots.val.length = p.count ∧
    c.pf.directory.sizes.val.length = p.count ∧
    ∃ left, Prefix c.tables p.count left gs

theorem reply_none : c.Reply none := ⟨fun _ h => by cases h⟩

theorem returned_indices {out : Option Packed} (reply : c.Reply out) (ready : c.Prepared)
    (heights : ∀ i, 0 < p.layout.rows i ∧ p.layout.rows i ≤ p.layout.cap)
    {t : Cursor} {s y : Transcript} (pass : c.execute out t s y) :
    c.indices = out := by
  cases out with
  | none => exact False.elim (c.error_reject ready pass)
  | some gs =>
    obtain ⟨trees,slots,sizes,left,trace⟩ := reply.complete gs rfl
    exact c.trace_indices trees slots sizes ready.initial.1 heights trace

theorem accepted {out : Option Packed} (reply : c.Reply out) (ready : c.Prepared)
    (heights : ∀ i, 0 < p.layout.rows i ∧ p.layout.rows i ≤ p.layout.cap)
    {t : Cursor} {s y : Transcript} (pass : c.execute out t s y) :
    c.accepts t s y := by
  have same := c.returned_indices reply ready heights pass
  have lengths := c.executed_lengths out ready pass
  rw [← same,execute,c.source_eq ready lengths] at pass
  exact pass

theorem source_iff (profile : c.InputMode) (t : Cursor) (s y : Transcript) :
    (c.Prepared ∧ c.execute c.indices t s y) ↔
      ∃ b : c.Process, c.verifies b t ∧ b.closed t.state = (s,y) :=
  (c.execute_iff profile ..).trans (c.deferred_iff ..)

theorem accepted_source {out : Option Packed} (reply : c.Reply out) (ready : c.Prepared)
    (heights : ∀ i, 0 < p.layout.rows i ∧ p.layout.rows i ≤ p.layout.cap)
    {t : Cursor} {s y : Transcript} (pass : c.execute out t s y) :
    ∃ b : c.Process, c.verifies b t ∧ b.closed t.state = (s,y) :=
  (c.deferred_iff ..).mp (c.accepted reply ready heights pass)

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
