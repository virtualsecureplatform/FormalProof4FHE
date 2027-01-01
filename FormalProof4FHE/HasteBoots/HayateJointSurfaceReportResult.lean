module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportMatch

@[expose] public section
/-! Reduce erroneous acceptances to replay of a single matching completed log. -/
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

open ByteOracle.Xof.Deferred.Packed (wrong)
namespace CallLog

theorem Publication.indexed
    (pub : recpt.Publication cfg obj a pk w header (view u))
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = capture view e xs ys)
    (methods : Methods obj a w view m fx out)
    (port : SizedPort obj a w view m fx)
    (init : Initial cfg pk ctx a w m s c)
    (cursor : Began (view u) app profile)
    (root : header.x.1 = ctx.data a w pk)
    (repeated : header.y.1 = header.x.1.2.2)
    (packet : Roster.Submitted header s (c.arg 3))
    (statement : header.represents pk claim) :
    ∃ (p : Game.ReaderPair α) (call : Pair cfg a w) (page : Stream), p.ctx = ctx ∧
      recpt.Indexed obj call rot.bytes sw.bytes ∧
      call.Checked pk (shown full call []) claim page rot.bytes sw.bytes ∧
      (p.submit cfg obj a).Ran call rot.bytes sw.bytes := by
  obtain ⟨ts,us,page,doc,doc',one,two⟩ := pub.matching ok completed
  have bound := pub.1
  rw [completed,capture] at bound
  have price := bill bound
  have read : ok.RegisteredCalls claim pk header page doc doc' ts xs us ys :=
    ⟨statement,KeyFields.from_setup ok.run init.key root repeated,packet,
      one.reading ok.first statement,two.reading ok.second statement⟩
  obtain ⟨front,main⟩ := addresses_of_trace
    (args := argumentsAt e.left.pcs (view e.left.beforePCS))
    one.sent.trace (fun _ mem => (one.sent.sized _ mem).fits)
  obtain ⟨back,key⟩ := addresses_of_trace
    (args := argumentsAt e.right.pcs (view e.right.beforePCS))
    two.sent.trace (fun _ mem => (two.sent.sized _ mem).fits)
  let p : Game.ReaderPair α := ⟨ctx,fun _ => front,fun _ _ => back⟩
  have starts : ok.Started p pk doc ts xs ys := ⟨main,key⟩
  obtain ⟨left,right⟩ := ok.sized init methods.columns methods.adaptation port claim
  have room : ok.Fits full doc doc' ts xs us ys :=
    ⟨left.bounds (b := true) (task := l) ok.first,
      right.bounds (b := false) (task := r) ok.second,le_trans (Nat.le_add_left _ _) price⟩
  have checked := ok.checked_of_segments methods init cursor full_limit starts room read
    one.sent.segment two.sent.segment
  have idx : Indexed recpt obj (ok.pair header app profile doc doc' ts xs us ys)
      rot.bytes sw.bytes :=
    ⟨argumentsAt e.left.pcs (view e.left.beforePCS),
      argumentsAt e.right.pcs (view e.right.beforePCS),completed,ok.first.decoded,ok.second.decoded⟩
  exact ⟨p,_,_,rfl,idx,checked,ok.ran init read.key starts room⟩

/-- A single matching transcript suffices to charge a false acceptance to the
adaptive packed game. Only the completed log ties the replay to the machine. -/
theorem Publication.exposes
    (pub : recpt.Publication cfg obj a pk w header (view u))
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = capture view e xs ys)
    (methods : Methods obj a w view m fx out)
    (port : SizedPort obj a w view m fx)
    (init : Initial cfg pk ctx a w m s c)
    (cursor : Began (view u) app profile)
    (root : header.x.1 = ctx.data a w pk)
    (repeated : header.y.1 = header.x.1.2.2)
    (packet : Roster.Submitted header s (c.arg 3))
    (statement : header.represents pk claim) (bad : wrong claim) :
    recpt.Exposes cfg obj ctx a pk w := by
  obtain ⟨p,call,page,rfl,idx,checked,ran⟩ :=
    pub.indexed ok completed methods port init cursor root repeated packet statement
  have bound := pub.1
  rw [within,idx.charge_eq,Nat.add_sub_cancel] at bound
  exact idx.exposes checked ran bad
    (le_trans (Nat.add_le_add_left (Submission.estimate checked) (7+2^31)) bound)

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
