module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportShown

@[expose] public section
/-! Carry the parent transcript across the projected port before proving circuit publication. -/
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

namespace Opening.Verified
open InputIndexedOracle (block)
variable (pass : op.Verified obj a w view b v k f)

/-- Crossing a successful projected call preserves the transcript invariant
independently of any circuit message or arithmetic checks. -/
theorem regular (sz : op.Sized a w)
    (run : Logged.Sent w start ts (view f.beforePCS) xs)
    (init : Range.current enc db start) (seen : CircuitFlow.Logged enc db w xs)
    (fork : let key := (pass.execution d ts xs).forkKey
            Journal.held enc db key (block w key 0 64))
    (close : let key := (pass.execution d ts xs).finishKey
             Journal.held enc db key (block w key 0 64)) :
    Range.current enc db (view f.stop) := by
  let e := pass.execution d ts xs
  have room : Side.Bounds e full := sz.bounds (b := b) (task := task) pass
  obtain ⟨_,es,parent⟩ := Range.next run.trace init seen pass.done
  rw [pass.start] at parent
  have shape := Growth.metadata e.path full_limit room.fork room.close
  have next := parent.sealed pass.room e.path shape e.result.state fork close
  erw [Side.resumed e (pass.entered (doc := d) (ts := ts) (xs := xs))] at next
  rw [pass.stop]
  exact ⟨rfl,_,next⟩

end Opening.Verified

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
