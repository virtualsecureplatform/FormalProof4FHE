module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportOpening

@[expose] public section
/-! State circuit publication using only a completed call log and the public inputs. -/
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

namespace CallLog

/-- Evidence for one circuit at the two recorded transcript boundaries.
The arithmetic is evaluated on the tapes of the observed ordinary queries. -/
structure Leg (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (small : k ≤ 1024) (rdr : RoleReader v b task) (h : Session v k)
    (pk : HayateStatementWords.Key) (d : task.P) (page : Stream) (start : Cursor)
    (regs : ArgumentsAt α) (ts : List Token) (xs : List Bytes) (op : Opening task.r) : Prop where
  opening : regs.Opens obj a w b v k op
  sent : Logged.Sent w start ts regs.receiver xs
  count : Draws.count ts = before task
  posts : Draws.posts small rdr h a w start ts xs d page
  arithmetic : ∀ valid dims, (op.ctx a w).publicChecks valid dims d (Draws.tapes w xs)
    (HayatePublicClaim.recorded pk h.x) page

/-- Existential replay of a completed pair. Both circuits publish the same payload.
The switching circuit starts exactly where the rotation PCS returned. -/
def Publication (recpt : CallLog α) (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (a : Setup) (pk : HayateStatementWords.Key) (w : World)
    (header : Session cfg.version k) (start : Cursor) :=
  recpt.within ∧ ∃ first second xs ys ts us page doc doc', ∃ (rot : Opening l.r) (sw : Opening r.r),
    recpt = pair first second xs ys ∧
    Leg obj a w cfg.small cfg.left header pk doc page start first ts xs rot ∧
    Leg obj a w cfg.small cfg.right header pk doc' page
      (resume rot.request first.receiver rot.parent) second us ys sw

theorem Leg.published
    (leg : Leg obj a w small rdr h pk d page (view u)
      (argumentsAt f.pcs (view f.beforePCS)) ts xs op)
    (pass : op.Verified obj a w view b v k f) :
    pass.Published small rdr h pk d page u ts xs := by
  have checks := leg.arithmetic (pass.valid small) pass.dimensions
  exact ⟨leg.count,leg.posts,checks.1,checks.2⟩

theorem Leg.reading
    (leg : Leg obj a w small rdr h pk d page (view u)
      (argumentsAt f.pcs (view f.beforePCS)) ts xs op)
    (pass : op.Verified obj a w view b v k f)
    (source : h.represents pk claim) :
    pass.Reading small rdr h claim d page u ts xs :=
  (leg.published pass).reading leg.sent.trace source

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
