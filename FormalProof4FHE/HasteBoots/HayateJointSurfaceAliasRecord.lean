module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAliasAddress

@[expose] public section
/-! Bind each pair of equal commitments to a common physical address using only the queries in a verifier receipt. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof.Deferred.Packed (Suite Pair)
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {L : ℕ} {D E : Type} {ctx : Contexts} {claim : Circuit.Statement k}
    {obj : Setup → Bool → Value α} {out : Emission α S} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {ts us : List Token} {xs ys : List Bytes}
    {header : Session cfg.version k} {doc : l.P} {doc' : r.P} {page : Stream}
variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}
open HayateRustCausal (Language Causal)
open Observations (Action Answer Captured closing)
open HayateFlow (Cursor)
variable {q : Application α k} {vm : Machine α S} {y : Cursor} {log : Observations.Record α}
open Submission (full full_limit)
open Notice (RoleReader)
variable {n : ℕ} {f : Span α S} {o : Opening n}
    {goal : Circuit.Statement k → Prop} {task : Circuit.Replay.Spec (Vectors.index b) k goal}
variable {env : Interface α S} {vms : World → Machine α S}
open ByteOracle.Xof.Deferred (resume)
open NativeBatch.Engine.Context (before)
open HayateCallList (effective)
variable {g : Span α S} {o' : Opening n} {op : Opening task.r}
    {small : k ≤ 1024} {rdr : RoleReader v b task} {d : task.P}
    {regs regs' : ArgumentsAt α} {start stop : Cursor} {recpt : CallLog α}
open HayateHistory (frames isChild Page)
open NativeTranscript (Transcript utf8 absorb challengeBytes)
open HayateRustFrames renaming outer → archive
open HayateRustTokens (Event)
open TranscriptFrame (Frame littleEndian)
open HayateParent (decoded)
open CircuitFlow (Visit Park snapshot)
open HayateConsistency (Log)
variable {tok tok' : Token} {x x' dest : Cursor} {owner : Transcript}
    {key label body : Bytes} {park : Park} {j : ℕ} {here : List Bytes}
    {X : Type} {enc : X ↪ Bytes} {db : Log X}
open Notice (Execution)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof (table receipt)
open ByteOracle.Xof.Submitted (hits)
open HayateSide (Memory)
open HayateConsistency (seen)
open Circuit.Replay.Sheet (address)
open Wire.Replay
variable {ex : Execution task a w} {bs cs : Bytes} {call : Pair cfg a w}
    {inputs : List (ByteOracle.Hash full)} {mem : Memory (ByteOracle.Hash full)}


/-- All choices of the propositional dimension witness yield the same
physical address on aliased logical rows. -/
def Opening.Coherent (o : Opening n) (a : Setup) (w : World) :=
  ∀ dims, HayateTableAliases.Compatible o.request.plan
    (address ((o.ctx a w).arrangement dims))

namespace Aliases

theorem coherent (pass : op.Verified obj a w view b v k f)
    (cover : hits full inputs (pass.execution d ts xs).inputs)
    (record : seen (receipt w inputs) mem) (free : mem.CollisionFree) :
    op.Coherent a w := by
  let ex := pass.execution d ts xs
  have accepted : ex.accepts op.bytes := pass.entered
  obtain ⟨dims,resolve⟩ := (ex.passed accepted).1.1.2
  have queries := (ex.reported_all cover).tables dims
  have logged := ByteOracle.Xof.calls (w := w) queries
  have bound := Directory.resolve.bound _ _ _ resolve logged record (Parameters.tail a) free
  intro dims'
  exact compatible (c := op.ctx a w) dims' bound

/-- The verifier may publish a contradictory digest receipt even if the
arithmetic checks would require a consistent directory. -/
theorem clashed (rep : Report full l r)
    (data : rep.log = receipt w inputs) (size : rep.log.length ≤ 2^40)
    (conflict : ∀ m : Memory (ByteOracle.Hash full), seen rep.log m → ¬m.CollisionFree)
    (cfg : Suite l r) (pk : HayateStatementWords.Key) (a : Setup) :
    After.exposed cfg pk a (table full w) rep := by
  refine ⟨?_,size,.inl (.inr (.inr ?_))⟩
  · change HayateConsistency.agrees rep.log _
    rw [data]
    exact ByteOracle.Xof.consistent _ _
  unfold Circuit.Replay.Judge.clashed
  rw [Circuit.Replay.Recorder.recorded _ _ _ _ size]
  exact conflict

end Aliases

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
