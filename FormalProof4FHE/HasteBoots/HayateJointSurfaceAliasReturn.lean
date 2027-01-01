module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAliasDelivered

@[expose] public section
/-! Recover the two role records from a completed execution or charge the conflicting receipt. -/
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

variable {p : Pair cfg (HayatePublicClaim.recorded pk header.x)}
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = CallLog.capture view e xs ys)
    (main : Logged.Sent w (view u) ts (view e.left.beforePCS) xs)
    (keySent : Logged.Sent w (view e.left.stop) us (view e.right.beforePCS) ys)
    (cursor : Began (view u) app profile)
    (root : header.x.1 = ctx.data a w pk)
    (bound : recpt.within) (clear : Audit.Clear w recpt.checkedDraws)
include ok completed main keySent cursor root bound clear

theorem returned (front : l.P) (back : r.P) (sz : rot.Sized a w ∧ sw.Sized a w)
    (order : Roster.order header true = List.ofFn rot.request.plan.layout.commit ∧
      Roster.order header false = List.ofFn sw.request.plan.layout.commit) :
    (Delivered obj true header a w rot (view u)
        (argumentsAt e.left.pcs (view e.left.beforePCS)) xs ∧
     Delivered obj false header a w sw (view e.left.stop)
        (argumentsAt e.right.pcs (view e.right.beforePCS)) ys ∧
     ∀ n, Safe w n (effective xs ++ effective ys)) ∨ recpt.Reviewed cfg obj ctx a pk w := by
  let call := ok.pair header app profile front back ts xs us ys
  let all := xs ++ call.left.forkKey :: call.left.finishKey :: ys
  let log := entire w all
  have origin : current idBytes log (view u) := by
    rw [cursor.start]
    exact ⟨rfl,[],CircuitFlow.Regular.start _ _ cursor.fit cursor.main⟩
  have seen : CircuitFlow.Logged idBytes log w xs :=
    fun _ mem _ => entry (List.mem_append_left _ mem)
  have later : CircuitFlow.Logged idBytes log w ys :=
    fun _ mem _ => entry (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
  have mid : current idBytes log (view e.left.stop) :=
    ok.first.regular (b := true) (task := l) (d := front) sz.1 main origin seen
      (entry (List.mem_append_right _ List.mem_cons_self))
      (entry (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have idx : recpt.Indexed obj call rot.bytes sw.bytes :=
    ⟨argumentsAt e.left.pcs (view e.left.beforePCS),
      argumentsAt e.right.pcs (view e.right.beforePCS),completed,ok.first.decoded,ok.second.decoded⟩
  have one : Aliases.Bill true call.left rot.bytes :=
    Aliases.bill (b := true) (task := l) (d := front) ok.first cfg.small sz.1 main origin seen
  have two : Aliases.Bill false call.right sw.bytes :=
    Aliases.bill (b := false) (task := r) (d := back) ok.second cfg.small sz.2 keySent mid later
  rcases Aliases.recover idx one two root bound clear with
    ⟨_,cov,cov',_,record,free⟩ | conflict
  · have safe := CallLog.all_draws ok completed main keySent cursor sz.1 front clear
    obtain ⟨first,second⟩ := (Feedback.secure safe).split
    have left := Aliases.coherent (b := true) (task := l) (d := front) (ts := ts) (xs := xs)
      ok.first cov record free
    have right := Aliases.coherent (b := false) (task := r) (d := back) (ts := us) (xs := ys)
      ok.second cov' record free
    exact .inl ⟨delivered (b := true) (task := l) ok.first cfg.small sz.1 main origin seen order.1 first left,
      delivered (b := false) (task := r) ok.second cfg.small sz.2 keySent mid later order.2 second right,safe⟩
  exact .inr conflict

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
