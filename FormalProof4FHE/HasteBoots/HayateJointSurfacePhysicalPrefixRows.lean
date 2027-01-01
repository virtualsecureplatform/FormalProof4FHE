module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalFusedRows

@[expose] public section
/-! Recover the grouped prefix rows, byte columns and final coefficient at each gate. -/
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

open HayateRustGateFold (Values)
variable {op : Opening (HayateLocations.count .prefixed k)}

theorem grouped_one (g : Fin k) (start : ℕ) :
    (grouped k 19 start 1)[g.val]? = some (19*g.val+start) := by
  simpa only [one_mul,Nat.add_zero] using grouped_at g 19 start (show 0 < 1 by decide)

theorem prefix_rows {ans : Values k}
    (ok : HayateDeferredStages.Valid (op.request.stages.source op.proof) true)
    (schedule : Notice.RoleReader.scheduled .prefixed k true op.request op.proof)
    (rows : ∀ g : Fin k, Recorded op 3 g.val 10 (HayateRustGreater.points u z h) (ans.rows g))
    (lo : ∀ g : Fin k, ByteRows op 4 (8*g.val) (halfQuery u z h false) (ans.digits g false))
    (hi : ∀ g : Fin k, ByteRows op 5 (8*g.val) (halfQuery u z h true) (ans.digits g true)) :
    HayateRustGateFold.Supplied u z h ans ok := by
  constructor
  · intro g
    exact (rows g).served (req := ⟨grouped k 19 16 1,10,true⟩)
      ok schedule rfl (grouped_one g 16) rfl
  intro g b j
  cases b
  · rw [(halves_order j).1]
    exact (lo g).served (req := ⟨grouped k 19 0 8,1,true⟩) ok schedule rfl j
      (grouped_at g 19 0 j.isLt) rfl
  · rw [(halves_order j).2,coefficient,← Nat.add_assoc]
    exact (hi g).served (req := ⟨grouped k 19 8 8,1,true⟩) ok schedule rfl j
      (grouped_at g 19 8 j.isLt) rfl

theorem finish_row
    (ok : HayateDeferredStages.Valid (op.request.stages.source op.proof) true)
    (schedule : Notice.RoleReader.scheduled .prefixed k true op.request op.proof)
    (g : Fin k)
    (point : HayateDeferredWeights.point (atQuery op 6 0) 18 0 = whole u (HayateRustGreater.total 10) h)
    (copy : lanes (atVector op 6 g.val 0) 0 = val) :
    Served (op.request.stages.source op.proof) ok false (19*g.val+16) (whole u (HayateRustGreater.total 10) h) val :=
  served (o := op) (i := 0) (c := g.val) (s := 6) (n := 18)
    (req := ⟨grouped k 19 16 1,1,false⟩) ok schedule rfl
    (grouped_one g 16) Nat.zero_lt_one point copy

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
