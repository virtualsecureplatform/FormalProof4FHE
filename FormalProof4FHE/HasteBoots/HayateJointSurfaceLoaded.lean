module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAdmission
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExecuted

@[expose] public section
/-! Relate one foreign verifier invocation to the typed raw machine. The table list, proof, parameter tag, layout option and stage fields remain observable in the caller. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open NativeUsizeMessage (Usize)
open NativeBatch.Engine (Context)
open HayateDeferredStages (Slot tables queries original ntt)
open HayateDeferredLayout (Source)
open HayateStageOrder (Same)
open HayateLocations (Version)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024

variable {α β : Type} {n : ℕ} {p : HayateReadRows.Plan n} {b : Bool} {v : Version} {k : ℕ}
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
open HayateRustRun (Effects)
open HayateRustVerifiers (params setup gates)
open ByteOracle.Xof.Deferred (Request)
open Notice.Headers.Session (geometry)
open NativeTranscript (Transcript)
open Wire.Replay (Cursor)
variable {S : Type} {m : Model α} {fx : Effects α S} {f : Span α S} {i : Entry}
    {q : ByteOracle.Xof.Deferred.Request n} {a : Setup} {w : World}
    {pf : Vectors.Proof} {t : Cursor} {x y : Transcript} {c : Call α}

/-- The caller's immutable projected parameters, fixed independently of the proof. -/
structure Parameters (b : Bool) (ps : Value α) : Prop where
  tag : ((ps.get 0).get 7).tag = b.toNat
  logical : (ps.get 0).get 0 = .word (if b then 18 else 8)
  width : (ps.get 0).get 1 = .word 8
  cap : b = true → ((((ps.get 0).get 7).get 0).get 2) = .word 8

/-- Unpack the fields read at the PCS boundary. The code object is indexed by the
public setup. The actual receiver is tracked in the state relation. -/
structure Loaded (object : Setup → Bool → Value α) (a : Setup) (c : Call α)
    (q : ByteOracle.Xof.Deferred.Request n) (pf : Vectors.Proof) : Prop where
  scheme : (((c.arg 0).get 0).get 7).tag = q.plan.layout.lift.toNat
  code : (c.arg 0).get 1 = object a q.plan.layout.lift
  context : (c.arg 0).get 2 = Values.digest q.stages.ctx
  registered : (c.arg 0).get 2 = Values.digest q.plan.layout.ctx
  role : (c.arg 0).get 3 = .word q.role
  roots : c.arg 2 = Values.points q.plan
  stages : c.arg 3 = Values.stages (q.stages.source pf)
  layouts : c.arg 4 = Values.layouts q.stages
  proof : c.arg 5 = Values.opening pf
  cap : q.plan.layout.cap = if q.plan.layout.lift then
    (((((c.arg 0).get 0).get 7).get 0).get 2).num else 1

variable {object : Setup → Bool → Value α}

theorem Loaded.mode (ps : Parameters b (c.arg 0)) (h : Loaded object a c q pf) :
    q.plan.layout.lift = b := by
  have he := h.scheme.symm.trans ps.tag
  have inj : Function.Injective Bool.toNat := by
    intro x y
    cases x <;> cases y <;> decide
  exact inj he

theorem Loaded.limit (ps : Parameters b (c.arg 0)) (h : Loaded object a c q pf) :
    q.plan.layout.cap = if b then 8 else 1 := by
  rw [h.cap,h.mode ps]
  cases b
  · rfl
  rw [ps.cap rfl]
  rfl

theorem Loaded.ctx (h : Loaded object a c q pf) :
    q.stages.ctx = q.plan.layout.ctx :=
  Values.digest_injective (h.context.symm.trans h.registered)

abbrev RawRun (a : Setup) (w : World) (q : ByteOracle.Xof.Deferred.Request n)
    (pf : Vectors.Proof) (t : Cursor) (x y : Transcript) :=
  Raw.executed (ByteOracle.Xof.Deferred.load q w a pf) t x y

structure Admitted (b : Bool) (v : Version) (k : ℕ) (a : Setup) (w : World)
    (q : ByteOracle.Xof.Deferred.Request n) (pf : Vectors.Proof) : Prop where
  shape : geometry v k b q
  cap : q.plan.layout.cap = if b then 8 else 1
  context : q.stages.ctx = q.plan.layout.ctx
  explicit : q.stages.explicit = b
  slots : b = true → q.stages.layouts = some (fun i => HayateGeometryLayout.native v k i.val)
  delayed : HayateParentBytes.direct v k → Raw.Group.accepts (Columns.plan b) (Columns.later b)
    (ByteOracle.Xof.Deferred.load q w a pf)
  schedule : Notice.RoleReader.scheduled v k b q pf

theorem Admitted.supplied (ok : Admitted b v k a w q pf) :
    q.plan.layout.lift = true → q.stages.explicit = true := by
  rw [ok.explicit]
  cases b
  · have g : HayateGeometry.Switching k q.plan := ok.shape
    simp [g.mode]
  simp

theorem Span.Valid.admit (methods : Settings m) (cfg : Columns.Public b (setup b f.call))
    (select : Profiled i v k) (small : k ≤ 1024) (num : gates b i f.call = k)
    (ps : Parameters b (f.pcs.arg 0)) (data : Loaded object a f.pcs q pf)
    (run : RawRun a w q pf t x y) (ok : f.Valid m fx b i) :
    Admitted b v k a w q pf := by
  obtain ⟨checks,layout⟩ := ok.census methods cfg select small num ps.cap
  rw [data.roots,data.stages] at checks
  rw [data.layouts] at layout
  obtain ⟨geo,slots,explicit,order⟩ :=
    Census.shape (q := q) (pf := pf) checks (data.mode ps) layout run.1
  refine ⟨geo,data.limit ps,data.ctx,explicit,slots,fun direct => ?_,order⟩
  have eq := select.direct_entry direct
  subst i
  exact ok.group_executed _ methods.columns methods.scan cfg data.proof

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
