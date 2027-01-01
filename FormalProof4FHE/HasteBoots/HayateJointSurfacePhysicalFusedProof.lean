module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalPrefixRows

@[expose] public section
/-! Bind continuity and monomial checks to the fused projected opening. -/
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

variable {op : Opening (HayateLocations.count .fused k)} {hdr : Session .fused k}

theorem cyclic_link (g : Fin k)
    (sent : Documents.Delivered obj true hdr a w op start regs xs)
    (valid : NativeBatch.Valid op.request.stages op.proof)
    (state : Recorded op (gateSlot g.val 0) 0 14
      (statePoints (divided res).1 (divided res).2.1 (divided res).2.2) (states rs))
    (prod : Recorded op (gateSlot g.val 1) 0 2
      (HayateRustCyclic.products (divided res).1 (divided res).2.1 (divided res).2.2) (deltas rs))
    (check : HayateRustCyclic.Checked st acc (divided res).1 (divided res).2.1
      (divided res).2.2 rs) (j : Fin 3) :
    Nonempty (Certificate (HayatePackedContinuity.residual g st acc j)
      (registered op valid).2 ((accTrack j).query res) 0) := by
  have shape : HayateGeometry.Rotation .fused k op.request.plan := sent.profile.shape
  have ok := valid_as (o := op) valid shape.mode
  rw [entry_eq (o := op) valid shape.mode ok]
  exact HayateRustCyclic.linked g st acc shape (sent.profile.slots rfl) res
    (cyclic_rows (op := op) ok sent.profile.schedule g state prod) check j

theorem monomial_link (g : Fin k)
    (sent : Documents.Delivered obj true hdr a w op start regs xs)
    (valid : NativeBatch.Valid op.request.stages op.proof)
    (point : HayateDeferredWeights.point (atQuery op (gateSlot g.val 2) 0) 18 0 = whole u z h)
    (copy : lanes (atVector op (gateSlot g.val 2) 0 0) 0 = ans (.inl (some 0)))
    (lo : ByteRows op (gateSlot g.val 3) 0 (halfQuery u z h false) (digits false))
    (hi : ByteRows op (gateSlot g.val 4) 0 (halfQuery u z h true) (digits true))
    (check : HayateRustDigit.record st u z h digits ans) (j : Factor 1) :
    Nonempty (Certificate (HayatePackedFused.tables g st j)
      (registered op valid).2 (whole u z h) (ans j)) := by
  have shape : HayateGeometry.Rotation .fused k op.request.plan := sent.profile.shape
  have ok := valid_as (o := op) valid shape.mode
  rw [entry_eq (o := op) valid shape.mode ok]
  obtain ⟨input,paid⟩ := monomial_rows (op := op) ok sent.profile.schedule g point copy lo hi
  exact HayateRustDigit.linked g u z h st shape (sent.profile.slots rfl) input paid check j

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
