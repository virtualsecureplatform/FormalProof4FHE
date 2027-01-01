module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAliasCost

@[expose] public section
/-! The ordinary PCS replay either supplies a common collision-free record or exposes a charged failure. -/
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

namespace Aliases
open CallLog (Indexed audit screen prefixQueries decideAudit reviewCost)
variable {sz : CallLog α}
    (idx : recpt.Indexed obj call bs cs) (left : Bill true call.left bs)
    (right : Bill false call.right cs)

include idx left right

theorem replay (pk : HayateStatementWords.Key) :
    (audit cfg obj a (call.prepare (pk := pk)) recpt).Gives w
      (some (Submission.actual full pk call)) (reviewCost call pk) := by
  have finish : Program.Gives (L := full)
      (Submission.finish (call.prepare (pk := pk)) (Side.output call.left) (Side.output call.right)) w
      (some (Submission.actual full pk call)) (call.inputs pk).length := by
    unfold Submission.finish
    exact Program.Gives.map _ (capture_ok (written left right pk) w).2
  obtain ⟨first,second,rfl,one,two⟩ := idx
  simp only [audit,CallLog.pair,one,two,reviewCost]
  exact then_ok left.read (then_ok right.read finish)

theorem recover (root : call.header.x.1 = ctx.data a w pk)
    (bound : recpt.within) (safe : Audit.Clear w recpt.checkedDraws) :
    (∃ ks : List (ByteOracle.Hash full), hits full ks call.left.inputs ∧
      hits full ks call.right.inputs ∧ ∃ m : Memory (ByteOracle.Hash full),
        seen (receipt w ks) m ∧ m.CollisionFree) ∨ recpt.Reviewed cfg obj ctx a pk w := by
  let rep := Submission.actual full pk call
  obtain ⟨record,cap⟩ := recorded idx left right pk bound
  by_cases ok : ∃ m : Memory (ByteOracle.Hash full), seen rep.log m ∧ m.CollisionFree
  · obtain ⟨m,actual,free⟩ := ok
    exact .inl ⟨rep.keys,record.roles.1,record.roles.2,m,
      by rw [←record.authentic]; exact actual,free⟩
  have conflict : ∀ m : Memory (ByteOracle.Hash full), seen rep.log m → ¬m.CollisionFree :=
    fun m got free => ok ⟨m,got,free⟩
  have eq : prefixQueries ctx a pk w = call.prepare (pk := pk) := by
    rw [Pair.prepare,root]
    rfl
  have done : (decideAudit cfg obj a (prefixQueries ctx a pk w) recpt
      (Audit.entries w recpt.checkedDraws)).Gives w (some rep) (reviewCost call pk) := by
    rw [decideAudit,dite_eq_right safe,eq]
    exact replay idx left right pk
  exact .inr ⟨_,_,(Audit.read_ok w recpt.checkedDraws).bind done,
    clashed rep record.authentic cap conflict cfg pk a,cost_bound idx left right pk bound⟩

end Aliases

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
