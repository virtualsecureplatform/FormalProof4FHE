module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceStageData

@[expose] public section
/-! The value of a registered call is determined by its public mode, row count, actual receiver state and operand values. This decoder has no world argument. -/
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

namespace Values
variable {p' : HayateReadRows.Plan n}

theorem plan_ext (mode : p.layout.lift = p'.layout.lift)
    (ctx : p.layout.ctx = p'.layout.ctx) (cap : p.layout.cap = p'.layout.cap)
    (rows : ∀ i j, i.val = j.val → p.layout.rows i = p'.layout.rows j)
    (eq : points (α := α) p = points p') : p = p' := by
  have cnt : p.count = p'.count := by
    rw [← points_length (α := α) p,← points_length (α := α) p',eq]
  have roots := roots_injective eq
  rcases p with ⟨n,⟨l,c,r,t,k,s⟩,_,_⟩
  rcases p' with ⟨n',⟨l',c',r',t',k',s'⟩,_,_⟩
  change n = n' at cnt
  subst n'
  have sizes : r = r' := funext fun i => rows i i rfl
  have commits : t = t' := List.ofFn_injective roots
  change l = l' at mode
  change c = c' at ctx
  change k = k' at cap
  subst_vars
  rfl

theorem input_ext {d e : NativeBatch.Input p}
    (ctx : d.ctx = e.ctx) (claim : d.claim = e.claim)
    (transforms : d.transforms = e.transforms) (layouts : d.layouts = e.layouts)
    (explicit : d.explicit = e.explicit) : d = e := by
  cases d
  cases e
  exact NativeBatch.Input.mk.injEq .. |>.mpr ⟨ctx,claim,transforms,layouts,explicit⟩

end Values

structure Operand (obj : Setup → Bool → Value α) (a : Setup)
    (b : Bool) (v : Version) (k : ℕ) (c : Call α) (cursor : HayateFlow.Cursor)
    (q : ByteOracle.Xof.Deferred.Request n) (pf : Vectors.Proof) : Prop where
  args : Loaded obj a c q pf
  parent : q.parent = cursor.current
  mode : q.plan.layout.lift = b
  heights : ∀ i, q.plan.layout.rows i = if b then HayateGeometry.height v k i.val else 1
  explicit : q.stages.explicit = b
  slots : q.stages.layouts =
    if b then some (fun i => HayateGeometryLayout.native v k i.val) else none
  valid : HayateDeferredStages.Valid (q.stages.source pf) b
  used : HayateStageReceipt.Transformed (HayateStageView.raw (q.stages.source pf))

variable {o : Opening n} {cursor : HayateFlow.Cursor}

theorem Opening.Verified.operand (pass : o.Verified obj a w view b v k f) :
    Operand obj a b v k f.pcs (view f.beforePCS) o.request o.proof := by
  obtain ⟨_,checks,_⟩ := pass.process
  have valid := checks.1.2.1
  have shape := pass.profile.shape
  have mode : o.request.plan.layout.lift = b := by
    cases b <;> exact shape.mode
  change HayateDeferredStages.Valid (o.request.stages.source o.proof) o.request.plan.layout.lift at valid
  rw [mode] at valid
  refine ⟨pass.args,pass.start.symm,mode,?_,pass.profile.explicit,?_,valid,pass.profile.transformed⟩
  · intro i
    cases b
    · exact o.request.plan.layout.single mode i
    exact shape.rows i
  cases b
  · have off : o.request.stages.layouts.isSome = false := valid.grouped
    cases eq : o.request.stages.layouts with
    | none => rfl
    | some xs => rw [eq] at off; contradiction
  exact pass.profile.slots rfl

namespace Operand
variable {q' : ByteOracle.Xof.Deferred.Request n} {pf' : Vectors.Proof}
    (h : Operand obj a b v k c cursor q pf) (g : Operand obj a b v k c cursor q' pf')
include h g

theorem plan_eq : q.plan = q'.plan := by
  exact Values.plan_ext (h.mode.trans g.mode.symm)
    (Values.digest_injective (h.args.registered.symm.trans g.args.registered))
    (h.args.cap.trans (by rw [g.args.cap,h.mode,g.mode]))
    (fun i j eq => by rw [h.heights,g.heights,eq]) (h.args.roots.symm.trans g.args.roots)

theorem unique : q = q' ∧ pf = pf' := by
  have pfEq := Values.opening_injective (h.args.proof.symm.trans g.args.proof)
  have same := plan_eq h g
  rcases q with ⟨p,d,sz,fit,x,r,src⟩
  rcases q' with ⟨p',d',sz',fit',x',r',src'⟩
  change p = p' at same
  subst p'
  have width : d = d' := Fin.ext (Nat.add_right_cancel (sz.symm.trans sz'))
  have parent : x = x' := h.parent.trans g.parent.symm
  have role : r = r' := Value.word.inj (h.args.role.symm.trans g.args.role)
  obtain ⟨claims,maps⟩ := Values.fields _ h.valid g.valid h.used
    (h.args.stages.symm.trans g.args.stages)
  have input : src = src' := Values.input_ext
    (Values.digest_injective (h.args.context.symm.trans g.args.context)) claims maps
    (h.slots.trans g.slots.symm) (h.explicit.trans g.explicit.symm)
  subst_vars
  exact ⟨rfl,rfl⟩

end Operand

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
