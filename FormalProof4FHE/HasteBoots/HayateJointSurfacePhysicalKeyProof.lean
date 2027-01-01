module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalKeyOrder

@[expose] public section
/-! Use the registered physical rows to certify the same gate's radix reconstruction and extraction. -/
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

open HayateDesign (Setup)
open HayateRustCalls (Value)
open Notice.Headers (Session)
open HayateFlow (Cursor)
open Protocol13NoPowSecurity (GoldPbsOutput)
open HayateMatrix (Certificate)
variable {α : Type} {a : Setup} {w : World}
    {obj : Setup → Bool → Value α} {header : Session v k} {start : Cursor}
    {regs : ArgumentsAt α} {xs : List Bytes}

open HayateRustSwitching (power mask target)
variable {op : Opening (keyCount k)} {acc : HayateTransform.Pair} {out : GoldPbsOutput}
    {point : HayateMatrix.Point 8}

theorem input_link (g : Fin k)
    (sent : Documents.Delivered obj false header a w op start regs xs)
    (valid : NativeBatch.Valid op.request.stages op.proof)
    (query : HayateDeferredWeights.point (atQuery op g.val 0) 8 0 = point)
    (rows : Fin 13 → V) (copies : ∀ j, lanes (atVector op g.val j.val 0) 0 = rows j)
    (checked : (∑ j, power j • rows j) = point.fold (HayateRustSwitching.offset acc)) :
    Nonempty (Certificate (HayatePackedSwitching.input g acc) (registered op valid).2 point 0) := by
  have shape : HayateGeometry.Switching k op.request.plan := sent.profile.shape
  have ok := valid_as (o := op) valid shape.mode
  rw [entry_eq (o := op) valid shape.mode ok]
  exact HayateRustSwitching.input_certificate ok shape rows
    (fun j => input_rows (o := op) ok sent.profile.schedule g j query (copies j)) checked

theorem extraction_link (g : Fin k)
    (sent : Documents.Delivered obj false header a w op start regs xs)
    (valid : NativeBatch.Valid op.request.stages op.proof)
    (query : HayateDeferredWeights.point (atQuery op (extractAt k g.val) 0) 8 0 = point)
    (answers : Factor 1 → V)
    (copy : ∀ j, lanes (atVector op (extractAt k g.val) 0 0) 0 = answers (.inl (some j)))
    (left : ∀ j, answers (.inr j) = point.fold (mask acc out))
    (right : answers (.inl none) = point.fold (HayateRustSwitching.target acc out)) (j : Factor 1) :
    Nonempty (Certificate (HayatePackedExtraction.tables g acc out j)
      (registered op valid).2 point (answers j)) := by
  have shape : HayateGeometry.Switching k op.request.plan := sent.profile.shape
  have ok := valid_as (o := op) valid shape.mode
  rw [entry_eq (o := op) valid shape.mode ok]
  exact HayateRustSwitching.extraction_certificate ok shape answers
    (fun j => extract_row (o := op) ok sent.profile.schedule g query (copy j)) left right j

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
