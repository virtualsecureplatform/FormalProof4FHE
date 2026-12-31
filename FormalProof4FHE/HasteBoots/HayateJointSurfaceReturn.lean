module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceInputs
public import FormalProof4FHE.HasteBoots.HayateJointNoticeChecked

@[expose] public section
/-! Read a successful projected call at its actual argument and transcript states. The row index comes from the submitted operands and the checked schedule. -/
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
open HayateRustEntry (param resolver nandStatements Applied)
open HayateRustAccepted (Prepared Mapped Resolved)
open HayateRustRun (Run)
variable {s : Surface} {e : Trace α S} {u z : S}
    {obj : Setup → Bool → Value α}
open Circuit Circuit.Replay
open Notice (RoleReader Execution)
open ByteOracle.Xof.Deferred (load resume)
open Wire (Bytes)
variable {goal : Circuit.Statement k → Prop} {task : Spec (Vectors.index b) k goal}
    {claim : Circuit.Statement k} {view : S → HayateFlow.Cursor}

structure Opening (n : ℕ) where
  request : ByteOracle.Xof.Deferred.Request n
  proof : Vectors.Proof
  result : Cursor
  parent : Transcript
  child : Transcript

namespace Opening
variable (o : Opening n)

def bytes := Vectors.codec.encode o.proof

abbrev ctx (a : Setup) (w : World) := load o.request w a o.proof

structure Returned (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (view : S → HayateFlow.Cursor) (c : Call α) (u z : S) : Prop where
  args : Loaded obj a c o.request o.proof
  raw : RawRun a w o.request o.proof o.result o.parent o.child
  start : (view u).current = o.request.parent
  done : (view u).parent = none
  room : (view u).children < 4
  stop : view z = resume o.request (view u) o.parent

structure Verified (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (view : S → HayateFlow.Cursor) (b : Bool) (v : Version) (k : ℕ) (f : Span α S) : Prop
    extends o.Returned obj a w view f.pcs f.beforePCS f.stop where
  profile : Admitted b v k a w o.request o.proof
  roots : f.checked.arg 9 = Values.points o.request.plan
  registered : f.checked.arg 10 = Values.stages (o.request.stages.source o.proof)

variable {o}

theorem Verified.size (h : o.Verified obj a w view b v k f)
    (reader : RoleReader v b task) (statement : Circuit.Statement k) :
    n = task.r := by
  have shape := h.profile.shape
  have lab := reader.publicKey statement
  cases b
  · change HayateGeometry.Switching k o.request.plan at shape
    obtain ⟨size,_⟩ := lab
    exact shape.size.trans size.symm
  change HayateGeometry.Rotation v k o.request.plan at shape
  obtain ⟨size,_⟩ := lab
  exact shape.size.trans size.symm

theorem Verified.passed (h : o.Verified obj a w view b v k f) :
    (o.ctx a w).accepts o.result o.parent o.child :=
  (o.ctx a w).executed_accepts (RoleReader.heights _ h.profile.shape h.profile.cap)
    ((Raw.executed_iff _ ..).mp h.raw)

theorem Verified.process (h : o.Verified obj a w view b v k f) :
    ∃ p : (o.ctx a w).Process, (o.ctx a w).verifies p o.result ∧
      p.closed o.result.state = (o.parent,o.child) :=
  (Context.deferred_iff ..).mp h.passed

theorem Verified.parsed (h : o.Verified obj a w view b v k f)
    (payload : f.pcs.arg 5 = Values.opening pf) :
    Vectors.parse o.bytes = some pf :=
  Values.opening_read (h.args.proof.symm.trans payload)

end Opening

/-- The semantics of one foreign verifier call. Its inputs need no PBS profile,
order, gate count or auxiliary header. -/
def Port (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (view : S → HayateFlow.Cursor) (m : Model α) (fx : Effects α S) :=
  ∀ c u z, m.primitive verifyProjected c → fx.leaf verifyProjected c u z →
    ∃ n, ∃ o : Opening n, o.Returned obj a w view c u z

theorem Span.Valid.verified {o : Opening n} (ok : f.Valid m fx b i)
    (methods : Settings m) (cfg : Columns.Public b (setup b f.call))
    (select : Profiled i v k) (small : k ≤ 1024) (num : gates b i f.call = k)
    (ps : Parameters b (f.pcs.arg 0))
    (h : o.Returned obj a w view f.pcs f.beforePCS f.stop) :
    o.Verified obj a w view b v k f := by
  have admitted := ok.admit methods cfg select small num ps h.args h.raw
  have ret := (methods.schedule _ ok.check.returns.primitive_call b v k
    (ok.active_check methods cfg select small num ps.cap)).1
  refine ⟨h,admitted,?_,?_⟩
  · rw [← h.args.roots,ok.roots,ret]
    rfl
  rw [← h.args.stages,ok.claims,ret]
  split <;> rfl

theorem Span.Valid.opened (ok : f.Valid m fx b i)
    (methods : Settings m) (cfg : Columns.Public b (setup b f.call))
    (select : Profiled i v k) (small : k ≤ 1024) (num : gates b i f.call = k)
    (ps : Parameters b (f.pcs.arg 0)) (port : Port obj a w view m fx)
    (reader : RoleReader v b task) (statement : Circuit.Statement k) :
    ∃ o : Opening task.r, o.Verified obj a w view b v k f := by
  obtain ⟨n,o,h⟩ := port _ _ _ ok.verify.returns.primitive_call (leaf ok.verify)
  have valid := ok.verified methods cfg select small num ps h
  cases valid.size reader statement
  exact ⟨o,valid⟩

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
