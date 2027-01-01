module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAliasRecord

@[expose] public section
/-! Read an accepted opening and bound all digest inputs before using the circuit equations. -/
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

structure Bill (b : Bool) {task : Circuit.Replay.Spec (Vectors.index b) k goal}
    (e : Execution task a w) (bs : Bytes) : Prop where
  written : writable full e.inputs
  read : Program.Gives (L := full) (Side.read a (Side.beginAt e bs) e.calls) w
    (some (Side.output e)) (e.inputs.length + 65)
  size : e.inputs.length ≤ e.sideCalls.length + Execution.allowance b

theorem side_keys (sent : Logged.Sent w start ts stop xs) :
    writable full (xs.filter (fun key => decide (CircuitFlow.retained key))) := by
  intro y hy
  obtain ⟨inxs,kept⟩ := List.mem_filter.mp hy
  obtain ⟨head,other⟩ := of_decide_eq_true kept
  refine (ByteOracle.on_hash _).mpr ⟨(sent.sized _ inxs).fits,fun bad => other bad.1,?_⟩
  intro d eq
  rw [eq] at head
  exact (by decide : (some (104 : InputIndexedOracle.Byte)) ≠ some 0) head

theorem cost (mode : ex.request.plan.layout.lift = b)
    (ok : ex.accepts bs) (valid : NativeBatch.Valid ex.request.stages ex.proof)
    (dims : ex.ctx.Dimensions) : Side.cost ex dims ≤ ex.inputs.length + 65 := by
  have draws := (ex.price mode ok).2
  have steps := ex.path.length valid
  rw [NativeBatch.dim,HayateDeferredParser.dimension,mode] at steps
  rw [Side.cost,Execution.inputs,dite_eq_left dims,Wire.Replay.Cursor.total]
  simp only [List.length_append,List.length_singleton]
  split_ifs at steps draws <;> omega

theorem bill (pass : op.Verified obj a w view b v k f)
    (small : k ≤ 1024) (sz : op.Sized a w)
    (run : Logged.Sent w start ts (view f.beforePCS) xs)
    (init : Range.current enc db start) (seen : CircuitFlow.Logged enc db w xs) :
    Bill b (pass.execution d ts xs) op.bytes := by
  let ex := pass.execution d ts xs
  have ok : ex.accepts op.bytes := pass.entered
  have valid : NativeBatch.Valid ex.request.stages ex.proof := pass.valid small
  have mode : ex.request.plan.layout.lift = b :=
    (RoleReader.shape small pass.profile.shape pass.profile.cap).1
  have bounds : Side.Bounds ex full := sz.bounds (b := b) (task := task) pass
  have inRange := Growth.fits_all ex.path bounds.close
  have requests : ∀ q ∈ ex.path.requests, Slice q.1 :=
    fun q mem => (inRange q mem).trans_lt full_limit
  have room := Logged.within ok valid bounds requests
  have dims := (ex.passed ok).1.1.2.choose
  refine ⟨?_,(Side.accepted ex room ok dims).weaken (cost mode ok valid dims),
    (ex.price mode ok).1⟩
  have fit := Growth.metadata ex.path full_limit bounds.fork bounds.close
  have seed := ex.ctx.bounded_seed ex.path valid dims
  obtain ⟨_,_,prior⟩ := Range.next run.trace init seen pass.done
  rw [pass.start] at prior
  change writable full ex.inputs
  rw [Execution.inputs,dite_eq_left dims]
  simp only [writable.merge]
  exact ⟨⟨⟨⟨side_keys run,Range.fork prior.frame fit bounds.fork⟩,room.dirs dims⟩,room.auth⟩,
    Range.closing ex.path fit seed _ bounds.close⟩

end Aliases

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
