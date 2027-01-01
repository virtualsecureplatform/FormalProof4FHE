module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceScript

@[expose] public section
/-! Execute one projected verifier import using its pre-call operands and the same byte world. -/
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
open MachineCode.Erasure (Base State project watch after)
open HayateRustFrames (misses)
open NativeBatch (parentLabel)
namespace Logged

variable {T : Type} {x y' : State α T} {target : Base T} {ops : Emission α (Base T)}
    {name : String} {start stop : Cursor}
open Notice (Execution)
variable {e' : Execution task a w} {op : Opening task.r} {payload : task.P}
    {bs : Bytes}

/-- Replay a single opening before its caller's other queries are
available. This only needs local sizes, the valid stage bound and a
successful projected verification. -/
theorem within (ok : e'.accepts bs) (valid : NativeBatch.Valid e'.request.stages e'.proof)
    (bounds : Side.Bounds e' full) (requests : ∀ q ∈ e'.path.requests, Slice q.1) :
    Side.Within e' full := by
  have pass := e'.passed ok
  have d := pass.1.1.2.choose
  have fit := e'.path.fits (bounds.fork.trans_lt full_limit)
    ((requests e'.path.gammaCall List.mem_cons_self).fits.trans_lt full_limit)
  have small := e'.ctx.bounded_seed e'.path valid d
  have key := Range.seed e'.path fit small
    (L := full) ((ByteOracle.Xof.Deferred.Packed.Adaptive.size e'.path e'.result.state).trans bounds.close)
  rw [e'.path.key_eq valid fit e'.request.size] at key
  exact ⟨bounds.fork,bounds.close,
    fun q h => ⟨(requests q h).fits,bounds.field q h⟩,
    fun d' => Range.directory _ d'.valid e'.request.fit (e'.few d'),
    Range.checked key pass.2.2⟩

theorem opening_cost (ok : e'.accepts bs)
    (valid : NativeBatch.Valid e'.request.stages e'.proof) (d : e'.ctx.Dimensions) :
    Side.cost e' d ≤ 4524316 := by
  have dir := e'.dir_cost d
  have passes := Vectors.cost (e'.passed ok).2.2
  have steps := e'.path.length valid
  rw [NativeBatch.dim,HayateDeferredParser.dimension] at steps
  rw [Side.cost,Wire.Replay.Cursor.total]
  obtain ⟨queries,draws⟩ := passes
  split_ifs at steps queries draws <;> omega

theorem open_ok (ok : e'.accepts bs) (valid : NativeBatch.Valid e'.request.stages e'.proof)
    (bounds : Side.Bounds e' full) (requests : ∀ q ∈ e'.path.requests, Slice q.1) :
    Program.Gives (L := full) (Side.read a (Side.beginAt e' bs) e'.calls) w
      (some (Side.output e')) (2^30) := by
  have d := (e'.passed ok).1.1.2.choose
  exact (Side.accepted e' (within ok valid bounds requests) ok d).weaken
    ((opening_cost ok valid d).trans (by decide))

def port (obj : Setup → Bool → Value α) (a : Setup) (b : Bool) (v : Version)
    (k n : ℕ) (args : ArgumentsAt α) : Program full (Option Cursor) :=
  match ArgumentsAt.decode obj a b v k n args with
  | none => Program.done none
  | some beginAt => (Side.read a beginAt []).map (Option.map Side.Result.finish)

theorem port_ok (pass : op.Verified obj a w view b v k f)
    (doc : task.P) (small : k ≤ 1024) (room : op.Sized a w)
    (requests : ∀ q ∈ pass.process.choose.requests, Slice q.1) :
    (port obj a b v k task.r (argumentsAt f.pcs (view f.beforePCS))).Gives w
      (some (view f.stop)) (2^30) := by
  let e := pass.execution doc [] []
  have ok : e.accepts op.bytes := pass.entered
  have bounds : Side.Bounds e full := room.bounds pass
  have paid := open_ok ok (pass.valid small) bounds requests
  have closed : e.finish = view f.stop := pass.closed
  rw [port,pass.decoded,←closed]
  exact paid.map (Option.map Side.Result.finish)

end Logged

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
