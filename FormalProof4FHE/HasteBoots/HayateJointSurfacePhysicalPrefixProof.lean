module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalFusedProof

@[expose] public section
/-! Bind the prefix monomial and each final state to the same projected opening. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4400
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

open HayateRustCyclic (Half Replies statePoints states deltas divided)
open AccumulatorPackedQueries (whole)
open HayateStageOrder (fusedGate)
open HayateRustDigit (halfQuery)
open HayateProjection (halves halves_order)
variable {u : HayateMatrix.Point 7} {z : HayateMatrix.Point 10} {h : Half}
    {digits : Bool → Fin 8 → V} {s : ℕ} {req : Request}
open HayateDesign (Setup)
open HayateRustCalls (Value)
open Notice.Headers (Session)
open HayateFlow (Cursor)
open Protocol13NoPowSecurity (GoldPbsOutput)
open HayateMatrix (Certificate)
variable {α : Type} {a : Setup} {w : World}
    {obj : Setup → Bool → Value α} {header : Session v k} {start : Cursor}
    {regs : ArgumentsAt α} {xs : List Bytes}

open Protocol13NoPowSecurity (GoldPbsInstance)
open HayateRustCyclic (edge initValue)
open HayateNative (accTrack)
open HayateRustGateFold (Values)
variable {st : GoldPbsInstance} {acc : HayateTransform.Pair} {res : Fin 18 → V}
    {rs : Replies} {ans : Factor 1 → V} {claim : HayateCircuit.Claim k}

variable {op : Opening (HayateLocations.count .prefixed k)} {hdr : Session .prefixed k}
    {answers : Values k} {gate : HayateMatrix.Point d}

theorem prefix_link
    (sent : Documents.Delivered obj true hdr a w op start regs xs)
    (valid : NativeBatch.Valid op.request.stages op.proof)
    (rows : ∀ g : Fin k, Recorded op 3 g.val 10 (HayateRustGreater.points u z h) (answers.rows g))
    (lo : ∀ g : Fin k, ByteRows op 4 (8*g.val) (halfQuery u z h false) (answers.digits g false))
    (hi : ∀ g : Fin k, ByteRows op 5 (8*g.val) (halfQuery u z h true) (answers.digits g true))
    (check : HayateRustGateFold.record u z h gate claim answers ans) (j : Factor 1) :
    Nonempty (Certificate (HayatePrefixProduct.tables claim d j)
      (registered op valid).2 (HayateRustGateFold.query (whole u z h) gate) (ans j)) := by
  have shape : HayateGeometry.Rotation .prefixed k op.request.plan := sent.profile.shape
  have ok := valid_as (o := op) valid shape.mode
  rw [entry_eq (o := op) valid shape.mode ok]
  exact HayateRustGateFold.linked u z h gate claim answers shape (sent.profile.slots rfl)
    (prefix_rows (op := op) (ans := answers) ok sent.profile.schedule rows lo hi) check j

theorem finish_link (g : Fin k)
    (sent : Documents.Delivered obj true hdr a w op start regs xs)
    (valid : NativeBatch.Valid op.request.stages op.proof)
    (point : HayateDeferredWeights.point (atQuery op 6 0) 18 0 = whole u (HayateRustGreater.total 10) h)
    (copy : lanes (atVector op 6 g.val 0) 0 = initValue u h (acc - HayateGate.start st)) :
    Nonempty (Certificate (HayatePrefixProduct.finish g st acc) (registered op valid).2 (edge u h) 0) := by
  have shape : HayateGeometry.Rotation .prefixed k op.request.plan := sent.profile.shape
  have ok := valid_as (o := op) valid shape.mode
  rw [entry_eq (o := op) valid shape.mode ok]
  exact HayateRustPrefix.finish g st u h shape (sent.profile.slots rfl) acc
    (finish_row (op := op) ok sent.profile.schedule g point copy)

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
