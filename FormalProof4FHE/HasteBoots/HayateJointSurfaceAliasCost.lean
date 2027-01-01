module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAliasReplay

@[expose] public section
/-! Account for both directory receipts and the challenge scan using the existing verifier query budget. -/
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

include left right in
theorem written (pk : HayateStatementWords.Key) : writable full (call.inputs pk) := by
  rw [Pair.inputs,writable.merge,writable.merge]
  exact ⟨⟨Range.public_keys _ _ _ _,left.written⟩,right.written⟩

include idx left right in
theorem cost_bound (pk : HayateStatementWords.Key) (bound : recpt.within) :
    7 + 2113565 + recpt.charge + (recpt.checkedDraws.length + reviewCost call pk) ≤ 2^40 := by
  have charge := idx.charge_eq
  rw [CallLog.within,charge,Nat.add_sub_cancel] at bound
  suffices Submission.price call pk + recpt.checkedDraws.length ≤
      3 * (call.left.calls.length + call.right.calls.length) + 19304748 by
    have h := idx.cost (pk := pk)
    omega
  rw [Submission.price_eq,Pair.inputs,List.length_append,List.length_append,
    Pair.prepare,PublicRows.count_both,idx.scan_length]
  have first := left.size
  have second := right.size
  change _ ≤ (call.left.calls.filter fun x => decide (CircuitFlow.retained x)).length + 4524251 at first
  change _ ≤ (call.right.calls.filter fun x => decide (CircuitFlow.retained x)).length + 3014493 at second
  have a := Audit.disjoint call.left.calls
  have b := Audit.disjoint call.right.calls
  have c := Audit.length (xs := call.left.calls)
  have d := Audit.length (xs := call.right.calls)
  omega

include idx left right in
theorem recorded (pk : HayateStatementWords.Key) (bound : recpt.within) :
    let rep := Submission.actual full pk call
    call.Recorded pk rep ∧ rep.log.length ≤ 2^40 := by
  have all := written left right pk
  have record : call.Recorded pk (Submission.actual full pk call) := by
    refine ⟨rfl,rfl,?_,?_⟩
    · rw [Submission.rekey]
      exact (capture_ok all w).1
    rw [Submission.rekey]
    rfl
  refine ⟨record,?_⟩
  have len := congrArg List.length record.entries
  rw [List.length_map,Report.keys,List.length_map] at len
  have total := cost_bound idx left right pk bound
  unfold reviewCost at total
  omega

end Aliases

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
