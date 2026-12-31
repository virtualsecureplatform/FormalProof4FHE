module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAccounting

@[expose] public section
/-! The pre-call registers determine the complete accepted opening, including the final verifier cursor and both returned transcripts, in a fixed byte world. -/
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

namespace Opening
variable {n : ℕ} {f g : Span α S} {one two : Opening n}

theorem eq_of_inputs (request : one.request = two.request) (proof : one.proof = two.proof)
    (first : (one.ctx a w).accepts one.result one.parent one.child)
    (second : (two.ctx a w).accepts two.result two.parent two.child) :
    one = two := by
  rcases one with ⟨q,p,t,x,y⟩
  rcases two with ⟨q',p',t',x',y'⟩
  change q = q' at request
  change p = p' at proof
  subst q' p'
  let c := ByteOracle.Xof.Deferred.load q w a p
  change c.accepts t x y at first
  change c.accepts t' x' y' at second
  obtain ⟨path,check,done⟩ := (NativeBatch.Engine.Context.deferred_iff ..).mp first
  obtain ⟨path',check',done'⟩ := (NativeBatch.Engine.Context.deferred_iff ..).mp second
  cases NativeBatch.Engine.Context.unique path path'
  have eq : t = t' := by
    have raw := check.2.2.symm.trans check'.2.2
    cases raw
    rfl
  subst t'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (done.symm.trans done')
  rfl

theorem Verified.unique (left : one.Verified obj a w view b v k f)
    (right : two.Verified obj a w view b v k g)
    (args : argumentsAt f.pcs (view f.beforePCS) = argumentsAt g.pcs (view g.beforePCS)) :
    one = two := by
  obtain ⟨req,proof⟩ := (left.operand.congr args).unique right.operand
  exact eq_of_inputs req proof left.passed right.passed

theorem Verified.same (left : one.Verified obj a w view b v k f)
    (right : two.Verified obj a w view b v k f) : one = two :=
  left.unique right rfl

end Opening

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
