module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAliasReceipt

@[expose] public section
/-! Evidence supplied by the accepted calls to the two role-specific arithmetic proofs. -/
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
variable {ex : Execution task a w} {bs cs : Bytes} {call : Pair cfg a w}
    {inputs : List (ByteOracle.Hash full)} {mem : Memory (ByteOracle.Hash full)}

open Range (current idBytes entry entire)
open Feedback (Replay)
open HayateRustPairs (Safe)
namespace Documents
variable {db' : Log Bytes}

/-- The caller supplies the submitted tables and a replay of its ordinary
queries. Coherence is obtained only after accounting for digest conflicts. -/
structure Delivered (obj : Setup → Bool → Value α) (b : Bool) (header : Session v k)
    (a : Setup) (w : World) (op : Opening n) (start : Cursor)
    (regs : ArgumentsAt α) (xs : List Bytes) : Prop where
  opens : regs.Opens obj a w b v k op
  profile : Admitted b v k a w op.request op.proof
  valid : NativeBatch.Valid op.request.stages op.proof
  ordered : header.ordered b op.request op.proof
  coherent : op.Coherent a w
  sized : op.Sized a w
  parent : regs.receiver.current = op.request.parent
  clear : regs.receiver.parent = none
  tokens : ∃ ts, Logged.Sent w start ts regs.receiver xs ∧
    Replay w start ts regs.receiver (effective xs)

theorem delivered (pass : op.Verified obj a w view b v k f)
    (small : k ≤ 1024) (sz : op.Sized a w)
    (run : Logged.Sent w start ts (view f.beforePCS) xs)
    (init : current idBytes db' start) (logged : CircuitFlow.Logged idBytes db' w xs)
    (ordered : Roster.order h b = List.ofFn op.request.plan.layout.commit)
    (secure : Feedback.Secure w (effective xs)) (aliases : op.Coherent a w) :
    Delivered obj b h a w op start (argumentsAt f.pcs (view f.beforePCS)) xs := by
  refine ⟨pass.opens,pass.profile,pass.valid small,?_,aliases,sz,pass.start,pass.done,
    ts,run,Feedback.replay run init logged secure⟩
  have late := fun h => (Raw.Group.adapter_iff _ _ (op.ctx a w)).mp (pass.profile.delayed h)
  cases b <;> exact ⟨ordered,late⟩

/-- The verifier provides these facts for the actual two openings. The
remaining checks concern only the recorded messages and arithmetic. -/
def Pair.Routed (p : Pair cfg (HayatePublicClaim.recorded pk header.x))
    (recpt : CallLog α) (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (start : Cursor) :=
  ∀ first second xs ys, recpt = CallLog.pair first second xs ys →
    (∀ n, Safe w n (effective xs ++ effective ys)) →
    ∀ (rot : Opening l.r) (sw : Opening r.r),
      Delivered obj true header a w rot start first xs →
      Delivered obj false header a w sw (resume rot.request first.receiver rot.parent) second ys →
      Checked cfg.small cfg.left header a w rot start first.receiver xs p.front p.page ∧
      Checked cfg.small cfg.right header a w sw
        (resume rot.request first.receiver rot.parent) second.receiver ys p.back p.page

theorem Pair.routed {p : Pair cfg (HayatePublicClaim.recorded pk header.x)}
    (check : p.Ordinary (header := header) recpt obj a w start) :
    p.Routed (header := header) recpt obj a w start :=
  fun first second xs ys eq safe rot sw one two =>
    check first second xs ys eq safe rot sw one.opens two.opens

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
