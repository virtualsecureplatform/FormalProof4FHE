module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMeasured

@[expose] public section
/-! Read the tasks against the posted header. Counting draw events and inspecting the setup fields are sufficient, independently of any reconstruction of the original statement. -/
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

open NativeBatch.Engine.Context (before)

namespace Draws

/-- The identity check and child framing do not advance the circuit schedule. -/
def cost : Token → ℕ
  | .bytes .. => 1
  | .field label _ _ => if label = HayateFlow.identity then 0 else 1
  | _ => 0

def count (ts : List Token) := (ts.map cost).sum

theorem amount {i j : Cursor} {t : Token} (event : HayateRustTokens.Event w i t j xs) :
    j.draws = i.draws + cost t := by
  cases event <;> simp [cost,HayateFlow.drawn,HayateFlow.message,HayateFlow.split,HayateFlow.join]

theorem counted {i j : Cursor} (h : HayateRustTokens.Trace w i ts j xs) :
    j.draws = i.draws + count ts := by
  induction h with
  | nil => simp [count]
  | cons first _ ih =>
    have paid := amount first
    simp only [count,List.map_cons,List.sum_cons] at *
    omega

end Draws

theorem KeyFields.from_setup (run : e.Accepted m fx s c u z)
    (pub : Trusted (c.arg 1) ctx a w pk)
    (rotation : h.x.1 = ctx.data a w pk) (switch : h.y.1 = h.x.1.2.2) :
    Headers h e := by
  constructor
  · rw [run.common_setup.1,rotation]
    exact pub
  rw [run.common_setup.2,switch,rotation]
  exact pub.switch

namespace Opening.Verified
variable {small : k ≤ 1024} {rdr : RoleReader v b task}
    {d : task.P} {op : Opening task.r}

structure Published (run : op.Verified obj a w view b v k f) (small : k ≤ 1024)
    (rdr : RoleReader v b task) (h : Session v k) (pk : HayateStatementWords.Key)
    (d : task.P) (page : Stream) (u : S) (ts : List Token) (xs : List Bytes) : Prop where
  count : Draws.count ts = before task
  posts : Draws.posts small rdr h a w (view u) ts xs d page
  arithmetic : run.checks small d (Draws.tapes w xs)
  register : task.register d (Notice.execute task a d (Draws.tapes w xs))
    (HayatePublicClaim.recorded pk h.x) page

theorem Published.reading {run : op.Verified obj a w view b v k f}
    (read : run.Published small rdr h pk d page u ts xs)
    (tr : HayateRustTokens.Trace w (view u) ts (view f.beforePCS) xs)
    (source : h.represents pk claim) :
    run.Reading small rdr h claim d page u ts xs := by
  refine ⟨(Draws.counted tr).trans (congrArg _ read.count),read.posts,read.arithmetic,?_⟩
  rw [← HayatePublicClaim.sent pk h.x _ source]
  exact read.register

end Opening.Verified

namespace Both
variable (ok : Both cfg obj a w view m fx s c u z e rot sw)

structure Published (ctx : Contexts) (pk : HayateStatementWords.Key)
    (header : Session cfg.version k) (page : Stream) (doc : l.P) (doc' : r.P)
    (ts : List Token) (xs : List Bytes) (us : List Token) (ys : List Bytes) : Prop where
  root : header.x.1 = ctx.data a w pk
  repeated : header.y.1 = header.x.1.2.2
  packet : Roster.Submitted header s (c.arg 3)
  rotation : ok.first.Published cfg.small cfg.left header pk doc page u ts xs
  switching : ok.second.Published cfg.small cfg.right header pk doc' page e.left.stop us ys

theorem Published.registered (h : ok.Published ctx pk header page doc doc' ts xs us ys)
    (pub : KeyFields.Trusted (c.arg 1) ctx a w pk)
    (sem : Interprets m fx out view w)
    (first : History m fx out u e.left.beforePCS ts xs)
    (second : History m fx out e.left.stop e.right.beforePCS us ys)
    (statement : header.represents pk claim) :
    ok.RegisteredCalls claim pk header page doc doc' ts xs us ys :=
  ⟨statement,KeyFields.from_setup ok.run pub h.root h.repeated,h.packet,
    h.rotation.reading (first.trace sem).1 statement,
    h.switching.reading (second.trace sem).1 statement⟩

end Both

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
