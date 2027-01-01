module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesRecorded

@[expose] public section
/-! Start both method replays before recovering any circuit document. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
noncomputable section
namespace Caller.Messages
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
variable {ex : Execution task a w} {bs cs : Bytes} {call : Pair cfg a w}
    {inputs : List (ByteOracle.Hash full)} {mem : Memory (ByteOracle.Hash full)}

open Range (current idBytes entry entire)
open Feedback (Replay)
open HayateRustPairs (Safe)


open InputIndexedOracle (block)
open NativeBatch.Engine (Context)
/-- A successful opening carries its own path and closing transcript.
Neither a circuit document nor a reconstruction of the output is needed. -/
theorem across (pass : o.Verified obj a w view b v k f)
    (sz : o.Sized a w)
    (run : Logged.Sent w start ts (view f.beforePCS) xs)
    (init : current enc db start) (read : CircuitFlow.Logged enc db w xs)
    (fork : let key := (NativeBatch.Path.forkKey o.request.stages o.request.parent).input
            Journal.held enc db key (block w key 0 64))
    (close : let key := pass.process.choose.finishKey o.result.state
             Journal.held enc db key (block w key 0 64)) :
    current enc db (view f.stop) := by
  obtain ⟨first,path,last,_⟩ := sz
  cases Context.unique pass.process.choose path
  obtain ⟨_,_,parent⟩ := Range.next run.trace init read pass.done
  rw [pass.start] at parent
  have shape := Growth.metadata pass.process.choose full_limit first.fits last.fits
  have next := parent.sealed pass.room pass.process.choose shape o.result.state fork close
  obtain ⟨p,_,finish⟩ := (Context.deferred_iff ..).mp pass.passed
  cases Context.unique pass.process.choose p
  erw [congrArg Prod.fst finish] at next
  rw [pass.stop]
  exact ⟨rfl,_,next⟩

/-- Turn the actual ordinary operations into replay evidence for every
helper, before decoding either circuit document. -/
theorem recordings
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = CallLog.capture view e xs ys)
    (main : Logged.Sent w (view u) ts (view e.left.beforePCS) xs)
    (key : Logged.Sent w (view e.left.stop) us (view e.right.beforePCS) ys)
    (cursor : Began (view u) app profile) (sz : rot.Sized a w)
    (clear : Audit.Clear w recpt.checkedDraws) :
    Recorded w ts (effective xs) ∧ Recorded w us (effective ys) := by
  let seed := (NativeBatch.Path.forkKey rot.request.stages rot.request.parent).input
  let done := ok.first.process.choose.finishKey rot.result.state
  let log := entire w (xs ++ seed :: done :: ys)
  have origin : current idBytes log (view u) := by
    rw [cursor.start]
    exact ⟨rfl,[],CircuitFlow.Regular.start _ _ cursor.fit cursor.main⟩
  have seen : CircuitFlow.Logged idBytes log w xs :=
    fun _ mem _ => entry (List.mem_append_left _ mem)
  have later : CircuitFlow.Logged idBytes log w ys :=
    fun _ mem _ => entry (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
  have mid : current idBytes log (view e.left.stop) :=
    across ok.first sz main origin seen
      (entry (List.mem_append_right _ List.mem_cons_self))
      (entry (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have safe : ∀ n, Safe w n (effective xs ++ effective ys) := by
    intro n
    apply clear.safe
    rw [completed,CallLog.capture,CallLog.pair_draws]
    intro x mem
    rcases List.mem_append.mp mem with front | back
    · obtain ⟨i,h,e⟩ := main.covered origin seen x front
      exact ⟨i,List.mem_append_left _ h,e⟩
    obtain ⟨i,h,e⟩ := key.covered mid later x back
    exact ⟨i,List.mem_append_right _ h,e⟩
  obtain ⟨left,right⟩ := (Feedback.secure safe).split
  exact ⟨⟨main.ordinary,_,_,Feedback.replay main origin seen left⟩,
    ⟨key.ordinary,_,_,Feedback.replay key mid later right⟩⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
