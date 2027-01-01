module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceTokenCost

@[expose] public section
/-! Recover the circuit equations independently of transcript publication. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
noncomputable section
namespace Caller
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
namespace Documents


open Circuit Circuit.Replay

/-- The number of effective calls follows from the two views of the same
receiver and the successful ordinary trace. Different witnesses for the
trace have the same draw count. -/
theorem Delivered.counted (delivered : Delivered obj b h a w op start regs xs)
    (sent : Logged.Sent w start ts regs.receiver xs) :
    Draws.count ts = (effective xs).length := by
  obtain ⟨other,record,_,db,here,ys,initial,logged,trace,same⟩ := delivered.tokens
  have count := (Draws.trace trace initial logged record.ordinary).1
  rw [same] at count
  exact Nat.add_left_cancel ((Draws.counted sent.trace).symm.trans count)

/-- The actual three checked sections supply the draw count, the arithmetic
and all opening links without any assumption about message publication. -/
structure Computed (b : Bool) {k : ℕ} {goal : Circuit.Statement k → Prop}
    (task : Circuit.Replay.Spec (Vectors.index b) k goal) (a : Setup) (w : World)
    (op : Opening task.r) (xs : List Bytes) (d : task.P) : Prop where
  count : (effective xs).length = before task
  arithmetic : let z := Notice.execute task a d (Draws.tapes w xs)
               ∀ (valid : NativeBatch.Valid op.request.stages op.proof) dims,
                 Arithmetic (b := b) task a d z ((op.ctx a w).arrangement dims)
                   ⟨(NativeBatch.scenario valid).size,(NativeBatch.batch valid).req⟩

theorem Computed.of_segments (front middle tail : List Bytes)
    (cut : effective xs = front ++ middle ++ tail)
    (early : front.length = task.xs.length) (late : tail.length = task.ys.length)
    (lookup : middle.length = (HayateGkr.calls task.j task.n).length ∧
      let x := (Notice.execute task a d (Draws.tapes w xs)).x
      ∀ pool suffix, Physical.Verified ((task.role d).registry x)
        ((((task.role d).registry x).data.play pool).run
          (middle.map (HayateRustAccess.page w) ++ suffix)) op a w)
    (products : let z := Notice.execute task a d (Draws.tapes w xs)
                ∀ valid, Products (b := b) task a d z (Physical.registered op valid)) :
    Computed b task a w op xs d := by
  refine ⟨?_,?_⟩
  · rw [cut,before,Circuit.calls]
    simp only [List.length_append,early,late,lookup.1,Nat.add_assoc]
  have result := lookup_segment (b := b) task d op front middle tail cut early lookup.2
  dsimp only
  intro valid dims
  have links := products valid
  exact ⟨links.early,links.bound,result.tree,links.late,links.linked,result.equations valid dims⟩

theorem Computed.leg (checked : Computed b task a w op xs d)
    (delivered : Delivered obj b h a w op start regs xs)
    (sent : Logged.Sent w start ts regs.receiver xs)
    (posts : Draws.posts small rdr h a w start ts xs d page)
    (registered : ∀ z, task.register d z (HayatePublicClaim.recorded pk h.x) page) :
    CallLog.Leg obj a w small rdr h pk d page start regs ts xs op := by
  refine ⟨delivered.opens,sent,(delivered.counted sent).trans checked.count,posts,?_⟩
  intro valid dims
  have p := checked.arithmetic valid dims
  exact ⟨.inr ⟨⟨p.early,p.bound,p.productTree,p.late,p.linked⟩,p.terminal⟩,registered _⟩

end Documents
end Caller

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
