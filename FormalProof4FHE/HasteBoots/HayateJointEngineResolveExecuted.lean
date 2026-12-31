module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveCanonical

@[expose] public section
/-! Equivalence between the original acceptance test and a run with a concrete packing result satisfying the insertion invariant. The bounds on physical rows are independent of the proof. -/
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

theorem indexed : c.Reply c.indices := by
  rw [indices]
  split
  next h =>
    constructor
    intro gs eq
    obtain rfl := Option.some.inj eq
    exact ⟨h.trees,h.slots,h.sizes,0,Resolution.Index.canonical c.tables h.valid⟩
  exact c.reply_none

def executed (t : Cursor) (parent child : Transcript) :=
  c.Prepared ∧ ∃ out, c.Reply out ∧ c.execute out t parent child

theorem executed_of {out : Option Packed} (reply : c.Reply out) (ready : c.Prepared)
    {t : Cursor} {s y : Transcript} (pass : c.execute out t s y) : c.executed t s y :=
  ⟨ready,out,reply,pass⟩

theorem executed_accepts (heights : ∀ i, 0 < p.layout.rows i ∧ p.layout.rows i ≤ p.layout.cap)
    {t : Cursor} {s y : Transcript} (pass : c.executed t s y) : c.accepts t s y := by
  obtain ⟨ready,out,reply,done⟩ := pass
  exact c.accepted reply ready heights done

theorem executed_iff (profile : c.InputMode)
    (heights : ∀ i, 0 < p.layout.rows i ∧ p.layout.rows i ≤ p.layout.cap)
    (t : Cursor) (s y : Transcript) :
    c.executed t s y ↔ c.accepts t s y := by
  refine ⟨c.executed_accepts heights,fun pass => ?_⟩
  obtain ⟨ready,done⟩ := (c.execute_iff profile ..).mpr pass
  exact c.executed_of c.indexed ready done

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
