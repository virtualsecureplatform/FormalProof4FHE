module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOrigin
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadPQ

@[expose] public section
/-! The two circuit readers are chosen before verification. The second reader can depend on the first result. The proof and all verifier addresses are obtained during execution. -/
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

structure Drivers (L : ℕ) (α D E : Type) where
  ctx : Contexts
  first : Roots → Reader L α D
  second : Roots → Side.Result → Reader L α E

def Drivers.submit (p : Drivers L α D E) (cfg : Suite l r)
    (obj : Setup → Bool → Value α) (a : Setup) : Submission L l r D E where
  leftCtx := p.ctx.rotation
  rightCtx := p.ctx.switching
  first := fun tags => (p.first tags).code obj a true cfg.version k l.r
  second := fun tags res => (p.second tags res).code obj a false cfg.version k r.r

structure Methods (obj : Setup → Bool → Value α) (a : Setup) (w : World) (view : S → HayateFlow.Cursor)
    (m : Model α) (fx : Effects α S) (out : Emission α S) : Prop where
  columns : Settings m
  adaptation : Adaptation m
  roots : Roster.Methods m
  verifier : Port obj a w view m fx
  events : Interprets m fx out view w
  labels : Draws.Released m fx out

structure Initial (cfg : Suite l r) (pk : HayateStatementWords.Key) (ctx : Contexts)
    (a : Setup) (w : World) (m : Model α) (s : Surface) (c : Call α) : Prop where
  publicData : Public m (c.arg 0) (c.arg 1)
  registered : Registered s cfg.version k (c.arg 2)
  key : KeyFields.Trusted (c.arg 1) ctx a w pk

structure Began (cursor : HayateFlow.Cursor) (app : Bytes) (profile : Digest) : Prop where
  start : cursor = HayateFlow.start app profile
  fit : app.length < lengthLimit
  main : app ≠ HayateChildren.app

variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}

namespace Both
variable (ok : Both cfg obj a w view m fx s c u z e rot sw)

def pair (header : Session cfg.version k) (app : Bytes) (profile : Digest)
    (doc : l.P) (doc' : r.P) (ts : List Token) (xs : List Bytes) (us : List Token)
    (ys : List Bytes) : Pair cfg a w :=
  ⟨header,app,profile,ok.first.execution (b := true) (task := l) doc ts xs,ok.second.execution (b := false) (task := r) doc' us ys⟩

structure Started (p : Drivers L α D E) (pk : HayateStatementWords.Key)
    (doc : l.P) (ts : List Token) (xs ys : List Bytes) : Prop where
  first : (p.first (p.ctx.roots a w pk)).Arrives w xs
    (argumentsAt e.left.pcs (view e.left.beforePCS))
  second : (p.second (p.ctx.roots a w pk) (Side.output
    (ok.first.execution (b := true) (task := l) doc ts xs))).Arrives w ys
      (argumentsAt e.right.pcs (view e.right.beforePCS))

theorem started (first : History m fx out u e.left.beforePCS ts xs)
    (second : History m fx out e.left.stop e.right.beforePCS us ys)
    (one : (p.first (p.ctx.roots a w pk)).Starts m fx out view w u)
    (two : (p.second (p.ctx.roots a w pk) (Side.output
      (ok.first.execution (b := true) (task := l) doc ts xs))).Starts m fx out view w e.left.stop) :
    ok.Started p pk doc ts xs ys :=
  ⟨one.arrives first ok.run.rotation,two.arrives second ok.run.switching⟩

structure Fits (L : ℕ) (doc : l.P) (doc' : r.P)
    (ts : List Token) (xs : List Bytes) (us : List Token) (ys : List Bytes) : Prop where
  left : Side.Bounds (ok.first.execution (b := true) (task := l) doc ts xs) L
  right : Side.Bounds (ok.second.execution (b := false) (task := r) doc' us ys) L
  calls : 3*(xs.length+ys.length)+19304748 ≤ 2^40

structure RegisteredCalls (claim : Circuit.Statement k) (pk : HayateStatementWords.Key)
    (header : Session cfg.version k) (page : Stream) (doc : l.P) (doc' : r.P)
    (ts : List Token) (xs : List Bytes) (us : List Token) (ys : List Bytes) : Prop where
  statement : header.represents pk claim
  key : KeyFields.Headers header e
  packet : Roster.Submitted header s (c.arg 3)
  rotation : ok.first.Reading cfg.small cfg.left header claim doc page u ts xs
  switching : ok.second.Reading cfg.small cfg.right header claim doc' page e.left.stop us ys

theorem ran (init : Initial cfg pk p.ctx a w m s c)
    (fields : KeyFields.Headers header e)
    (start : ok.Started p pk doc ts xs ys) (room : ok.Fits L doc doc' ts xs us ys) :
    (p.submit cfg obj a).Ran (ok.pair header app profile doc doc' ts xs us ys) rot.bytes sw.bytes := by
  have eq := fields.prepared ok.run init.key
  have tags : keyRoots (ok.pair header app profile doc doc' ts xs us ys) = p.ctx.roots a w pk := by
    change (header.x.1.1, header.x.1.2.2.2) = _
    rw [eq]
    rfl
  refine ⟨?_,?_,?_,?_,room.left,room.right⟩
  · change p.ctx.rotation = header.x.1.2.1
    rw [eq]
    rfl
  · change p.ctx.switching = header.x.1.2.2.1
    rw [eq]
    rfl
  · rw [tags]
    exact start.first.returned ok.first
  rw [tags]
  exact start.second.returned ok.second

end Both

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
