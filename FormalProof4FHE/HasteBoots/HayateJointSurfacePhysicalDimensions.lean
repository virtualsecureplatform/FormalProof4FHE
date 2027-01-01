module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalPrefixProof

@[expose] public section
/-! Derive the dimensions of the actual query and answer arrays from the accepted schedule. -/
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

def questionsAt (o : Opening r) (s : ℕ) := (sub o.request.stages.claim.2.1 s).val
def columnsAt (o : Opening r) (s : ℕ) := (sub o.request.stages.claim.2.2 s).val

structure Dimensions (o : Opening r) (s d n : ℕ) : Prop where
  questions : (questionsAt o s).length = n
  columns : (columnsAt o s).length = d
  height : ∀ j : Fin d, (sub (sub o.request.stages.claim.2.2 s) j.val).val.length = n

theorem dimensions
    (ok : HayateDeferredStages.Valid (o.request.stages.source o.proof) b)
    (schedule : Notice.RoleReader.scheduled v k b o.request o.proof)
    (hit : (requests v b k (equal o.request.plan))[s]? = some req) :
    Dimensions o s req.tables.length req.queries := by
  let src := o.request.stages.source o.proof
  have order : HayateStageView.raw src = requests v b k (equal o.request.plan) := schedule
  rw [←order,HayateStageView.raw] at hit
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.getElem_ofFn] at eq
  let slot : HayateDeferredStages.Slot src := ⟨s,by simpa only [List.length_ofFn] using lt⟩
  obtain ⟨ord,len,_⟩ := Request.mk.inj eq
  have size : (tables src slot).length = req.tables.length :=
    (List.length_map _).symm.trans (congrArg List.length ord)
  have good := ok.stage slot
  refine ⟨len,good.parent.trans size,?_⟩
  intro j
  exact (good.checked ⟨j.val,j.isLt.trans_eq size.symm⟩).parent.trans len

variable {op : Opening (HayateLocations.count .fused k)} {hdr : Session .fused k}

theorem gate_dimensions
    (sent : Documents.Delivered obj true hdr a w op start regs xs)
    (g : Fin k) (hj : j < 5) (hit : (fusedGate g.val)[j]? = some req) :
    Dimensions op (gateSlot g.val j) req.tables.length req.queries := by
  have shape : HayateGeometry.Rotation .fused k op.request.plan := sent.profile.shape
  exact dimensions (o := op) (req := req) (valid_as (o := op) sent.valid shape.mode)
    sent.profile.schedule ((gate_slot _ g hj).trans hit)

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
