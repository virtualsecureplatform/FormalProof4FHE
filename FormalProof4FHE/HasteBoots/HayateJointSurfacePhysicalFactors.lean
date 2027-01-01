module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalFactorOrder

@[expose] public section
/-! Bind submitted product factors to the transformed coefficient and public rows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 1500
set_option exponentiation.threshold 1024

open HayateProfiles (Tape)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateRustSeries (flatten)
open HayateRepresentable (serial mapped)
open HayateRustAccess (page)
open InputIndexedOracle (World)
open Wire (Bytes)
open HayateAtomic (V)
open HayateLocations (Version keyCount)
open HayateDeferredLayout (item sub empty)
open HayateDeferredStages (queries ntt tables original stages)
open HayateStageOrder (Request grouped block across shared direct)
open HayateStageView (equal)
open HayateSourceOrder (requests at_gate block_at)
open HayateRustLanes (Served)
open HayateDeferredBytes (Question)
open HayateMatrix (Point)
open HayateRustFactorTables (spacing coefficient publicRow termIndex Provided Funded)
open HayateHadamard (Input Term Factor)
open HayateTerminalMessages renaming start → offset
open WhirProofBytes (Vec)
open WhirMultiProof (Raw)
open Caller

namespace Caller.Physical
variable {r n k d g j c m i t : ℕ} {v : Version} {b x : Bool} {o : Opening r}
    {q : Question} {val : V} {pt : HayateMatrix.Point n}

def cell (o : Opening r) (b : Bool) (g i : ℕ) :
    HayateHadamard.Input (factors b) g → Vec Raw
  | .inl (h,a) => atVector o (offset b (g+1)) ((factors b+1)*a.val+termIndex h) i
  | .inr h => atVector o (offset b (g+1)+1) h.val i

theorem provided
    (ok : HayateDeferredStages.Valid (o.request.stages.source o.proof) b)
    (schedule : Notice.RoleReader.scheduled v (g+1) b o.request o.proof)
    (trial : i < shared (g+1))
    (left : HayateDeferredWeights.point (atQuery o (offset b (g+1)) i) n 0 = pt)
    (right : HayateDeferredWeights.point (atQuery o (offset b (g+1)+1) i) n 0 = pt)
    (h : HayateHadamard.Input (factors b) g) (value : lanes (cell o b g i h) 0 = val) :
    Provided ok v pt h val := by
  rcases h with ⟨j,a⟩ | j <;> rw [Provided] <;> rw [cell] at value
  · have hit := first_stage b v (g+1) (equal o.request.plan)
    have col := coefficient_at (b := b) (g := a.val) (k := g+1) (j := termIndex j) v
      a.isLt (HayateRustFactorTables.termIndex_le j)
    have got := served (o := o) (b := b) (v := v) (k := g+1) (s := offset b (g+1))
      (n := n) (pt := pt) (val := val) (i := i) (c := (factors b+1)*a.val+termIndex j)
      (t := coefficient b v a.val (termIndex j)) (req := ⟨coefficients b v (g+1),shared (g+1),true⟩)
      ok schedule hit col trial left value
    exact got
  have hit := second_stage b v (g+1) (equal o.request.plan)
  have col := public_at (b := b) (j := j.val) v (g+1) j.isLt
  have got := served (o := o) (b := b) (v := v) (k := g+1) (s := offset b (g+1)+1)
    (n := n) (pt := pt) (val := val) (i := i) (c := j.val)
    (t := publicRow b v (g+1) j.val) (req := ⟨publicRows b v (g+1),shared (g+1),false⟩)
    ok schedule hit col trial right value
  exact got

open HayateDesign (Setup)
open HayateRustCalls (Value)
open Notice.Headers (Session)
open HayateFlow (Cursor)
variable {α : Type} {a : Setup} {w : World}
    {obj : Setup → Bool → Value α} {head : Session v k} {start : Cursor}
    {regs : ArgumentsAt α} {xs : List Bytes}

/-- All certificates for the same physical entry follow from the
accepted schedule and the two checked queries. -/
structure Supports (o : Opening r) (b : Bool) (g : ℕ)
    (data : HayateHadamard.Data r d n (factors b) g) (ent : Entry r) : Prop where
  certified : ∀ (i : ℕ), i < shared (g+1) → ∀ pt : HayateMatrix.Point (n+1),
    HayateDeferredWeights.point (atQuery o (offset b (g+1)) i) (n+1) 0 = pt →
    HayateDeferredWeights.point (atQuery o (offset b (g+1)+1) i) (n+1) 0 = pt →
    ∀ h, Nonempty (HayateMatrix.Certificate (data.tables h) ent.2 pt
      (lanes (cell o b g i h) 0))

theorem Supports.of_funded {data : HayateHadamard.Data r d n (factors b) g} {ent : Entry r}
    {ok : HayateDeferredStages.Valid (o.request.stages.source o.proof) b}
    (schedule : Notice.RoleReader.scheduled v (g+1) b o.request o.proof)
    (paid : HayateRustFactorTables.Funded ok v ent data) : Supports o b g data ent := by
  constructor
  intro i trial pt left right h
  exact paid (provided ok schedule trial left right h rfl)

theorem main_factors {op : Opening (HayateLocations.count v (g+1))}
    {header : Session v (g+1)} (small : g+1 ≤ 1024)
    (sent : Documents.Delivered obj true header a w op start regs xs)
    (valid : NativeBatch.Valid op.request.stages op.proof) :
    Supports op true g (HayatePackedRotation.product v small) (registered op valid) := by
  have shape : HayateGeometry.Rotation v (g+1) op.request.plan := sent.profile.shape
  have check := valid_as (o := op) valid shape.mode
  exact Supports.of_funded sent.profile.schedule (HayateRustFactorTables.funded_main
    shape (sent.profile.slots rfl) (entry_eq (o := op) valid shape.mode check).symm small)

theorem key_factors {op : Opening (keyCount (g+1))}
    {header : Session v (g+1)} (small : g+1 ≤ 1024)
    (sent : Documents.Delivered obj false header a w op start regs xs)
    (valid : NativeBatch.Valid op.request.stages op.proof) :
    Supports op false g (HayatePackedSwitching.product v small) (registered op valid) := by
  have shape : HayateGeometry.Switching (g+1) op.request.plan := sent.profile.shape
  have check := valid_as (o := op) valid shape.mode
  exact Supports.of_funded sent.profile.schedule (HayateRustFactorTables.funded_key
    shape (entry_eq (o := op) valid shape.mode check).symm v small)

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
