module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoaded

@[expose] public section
/-! Count the original public inputs before NAND conversion or wire resolution. The fused verifier admits the registered multiple-gate profile. -/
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

def size (s : Surface) (data : Value α) : ℕ :=
  match s with
  | .direct16 => 1
  | .batch16 | .nand17 => data.len
  | .wired17 => (data.get 1).len

structure Adaptation (m : Model α) : Prop where
  map : ∀ c, m.primitive nandStatements c → (c.arg 0).get 1 = .word 728 →
    c.out.len = (c.arg 1).len
  wire : ∀ c, m.primitive resolver c → c.out.len = ((c.arg 0).get 1).len

theorem Adaptation.length (h : Adaptation m) {cfg data out : Value α}
    (width : cfg.get 1 = .word 728) (map : Mapped m cfg data out) : out.len = data.len := by
  obtain ⟨c,call,rfl,rfl,_,rfl⟩ := map
  exact h.map _ call width

theorem Adaptation.count (h : Adaptation m) {cfg data proof : Value α}
    (width : cfg.get 1 = .word 728) (prep : Prepared m s cfg data proof (c.arg 2)) :
    gates true s.kind c = size s data := by
  cases s
  · rfl
  · exact congrArg Value.len prep
  · exact h.length width prep
  obtain ⟨ss,⟨r,call,rfl,_,_,rfl⟩,converted⟩ := prep
  exact (h.length width converted).trans (h.wire _ call)

/-- Public parameters and setup fixed before selecting a proof. -/
structure Public (m : Model α) (bundle key : Value α) : Prop where
  read : ∀ p, Applied m param bundle p →
    Parameters true (p.get 0) ∧ Parameters false ((p.get 8).get 0)
  main : Columns.Public true (key.get 2)
  switch : Columns.Public false ((key.get 2).get 2)

theorem Public.lift {bundle key : Value α} (h : Public m bundle key) :
    Rotation m bundle := fun p get => (h.read p get).1.tag

structure Registered (s : Surface) (v : Version) (k : ℕ) (data : Value α) : Prop where
  version : HayateRustSchedule.branch s.kind = v
  count : size s data = k
  positive : 1 ≤ k
  small : k ≤ 1024
  batch : s = .batch16 → 1 < k

theorem Registered.profile {data : Value α} (h : Registered s v k data) :
    Profiled s.kind v k := by
  refine ⟨h.version,?_⟩
  rw [← h.version]
  cases s
  · rw [← h.count]
    rfl
  · have n : k ≠ 1 := ne_of_gt (h.batch rfl)
    change false = (k == 1)
    simp [n]
  · rfl
  · rfl

namespace Trace.Accepted
variable (ok : e.Accepted m fx s c u z) (pub : Public m (c.arg 0) (c.arg 1))
include ok pub

theorem parameters :
    Parameters true (e.left.pcs.arg 0) ∧ Parameters false (e.right.pcs.arg 0) := by
  rw [ok.rotation.paramsArg,ok.switching.paramsArg]
  change Parameters true ((e.left.call.arg 0).get 0) ∧
    Parameters false ((e.right.call.arg 1).get 0)
  rw [ok.handoff.parameter]
  exact pub.read _ ok.arguments.parameters

theorem keys :
    Columns.Public true (setup true e.left.call) ∧
    Columns.Public false (setup false e.right.call) :=
  by
    change Columns.Public true (e.left.call.arg 1) ∧ Columns.Public false (e.right.call.arg 2)
    rw [ok.common_setup.1,ok.common_setup.2]
    exact ⟨pub.main,pub.switch⟩

theorem counts (input : Adaptation m) (reg : Registered s v k (c.arg 2)) :
    gates true s.kind e.left.call = k ∧ gates false s.kind e.right.call = k := by
  rw [ok.gates_match]
  exact and_self_iff.mpr ((input.count pub.main.lwe ok.input).trans reg.count)

end Trace.Accepted

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
