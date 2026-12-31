module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReturn
public import FormalProof4FHE.HasteBoots.HayateJointPackedSuite

@[expose] public section
/-! Both projected openings in a successful projected PBS verification, including the two original directory slices and the proof fields below the wired wrapper. -/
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
open ByteOracle.Xof.Deferred.Packed (Suite)
open HayateRustAccepted (submitted)
open HayateRustRoles (mainSlot keySlot)
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {rot : Opening l.r} {sw : Opening r.r}

structure Both (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (view : S → HayateFlow.Cursor) (m : Model α) (fx : Effects α S) (s : Surface)
    (c : Call α) (u z : S) (e : Trace α S) (rot : Opening l.r) (sw : Opening r.r) : Prop where
  run : e.Accepted m fx s c u z
  first : rot.Verified obj a w view true cfg.version k e.left
  second : sw.Verified obj a w view false cfg.version k e.right

namespace Both
variable (h : Both cfg obj a w view m fx s c u z e rot sw)
include h

theorem proofs :
    let pf := (submitted s (c.arg 3)).get 1
    pf.get (mainSlot s.kind) = Values.opening rot.proof ∧
      (pf.get (keySlot s.kind)).get 5 = Values.opening sw.proof :=
  ⟨h.run.submitted_proofs.1.symm.trans h.first.args.proof,
    h.run.submitted_proofs.2.symm.trans h.second.args.proof⟩

theorem unique {rotPf swPf : Vectors.Proof}
    (main : ((submitted s (c.arg 3)).get 1).get (mainSlot s.kind) = Values.opening rotPf)
    (key : (((submitted s (c.arg 3)).get 1).get (keySlot s.kind)).get 5 = Values.opening swPf) :
    rot.proof = rotPf ∧ sw.proof = swPf :=
  ⟨Values.opening_injective (h.proofs.1.symm.trans main),
    Values.opening_injective (h.proofs.2.symm.trans key)⟩

theorem same_key :
    (e.left.pcs.arg 0).get 1 = obj a true ∧ (e.right.pcs.arg 0).get 1 = obj a false := by
  have l : HayateGeometry.Rotation cfg.version k rot.request.plan := h.first.profile.shape
  have r : HayateGeometry.Switching k sw.request.plan := h.second.profile.shape
  rw [h.first.args.code,h.second.args.code,l.mode,r.mode]
  exact ⟨rfl,rfl⟩

theorem handoff : view e.right.start = resume rot.request (view e.left.beforePCS) rot.parent := by
  rw [h.run.next,h.first.stop]

end Both

theorem openings (cfg : Suite l r) (statement : Circuit.Statement k)
    (settings : Settings m) (inputs : Adaptation m) (pub : Public m (c.arg 0) (c.arg 1))
    (reg : Registered s cfg.version k (c.arg 2)) (port : Port obj a w view m fx)
    (run : Run library m fx (.body (rootId s)) c u z) :
    ∃ e rot sw, Both cfg obj a w view m fx s c u z e rot sw := by
  obtain ⟨e,ok⟩ := accepted pub.lift run
  obtain ⟨lp,rp⟩ := ok.parameters pub
  obtain ⟨lk,rk⟩ := ok.keys pub
  obtain ⟨lc,rc⟩ := ok.counts pub inputs reg
  obtain ⟨rot,left⟩ := ok.rotation.opened settings lk reg.profile cfg.small lc lp port
    cfg.left statement
  obtain ⟨sw,right⟩ := ok.switching.opened settings rk reg.profile cfg.small rc rp port
    cfg.right statement
  exact ⟨e,rot,sw,ok,left,right⟩

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
