module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalLateOrder

@[expose] public section
/-! Read the state, delta, transformed accumulator and both digit halves at their exact positions. -/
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

/-- One query for a group of eight adjacent digit columns. -/
structure ByteRows (o : Opening r) (s base : ℕ) (pt : HayateMatrix.Point 18)
    (digits : Fin 8 → V) : Prop where
  point : HayateDeferredWeights.point (atQuery o s 0) 18 0 = pt
  values : ∀ j : Fin 8, lanes (atVector o s (base + j.val) 0) 0 = digits j

theorem ByteRows.served {base : ℕ} {p : HayateMatrix.Point 18} {data : Fin 8 → V}
    (rows : ByteRows o s base p data)
    (ok : HayateDeferredStages.Valid (o.request.stages.source o.proof) true)
    (schedule : Notice.RoleReader.scheduled v k true o.request o.proof)
    (hit : (requests v true k (equal o.request.plan))[s]? = some req)
    (j : Fin 8) (column : req.tables[base+j.val]? = some t) (trials : req.queries = 1) :
    Served (o.request.stages.source o.proof) ok req.transform t p (data j) :=
  Caller.Physical.served (o := o) (i := 0) (c := base+j.val) (s := s) (n := 18)
    (req := req) ok schedule hit column (by rw [trials]; exact Nat.zero_lt_one)
    rows.point (rows.values j)

variable {op : Opening (HayateLocations.count .fused k)}

theorem cyclic_rows
    (ok : HayateDeferredStages.Valid (op.request.stages.source op.proof) true)
    (schedule : Notice.RoleReader.scheduled .fused k true op.request op.proof)
    (g : Fin k) {rs : Replies}
    (state : Recorded op (gateSlot g.val 0) 0 14 (statePoints u z h) (states rs))
    (prod : Recorded op (gateSlot g.val 1) 0 2 (HayateRustCyclic.products u z h) (deltas rs)) :
    HayateRustCyclic.Supplied g u z h ok rs := by
  exact ⟨state.served (req := ⟨[20*g.val+17],14,false⟩) ok schedule
    (gate_slot _ g (show 0 < 5 by decide)) rfl rfl,
    prod.served (req := ⟨[20*g.val+16],2,false⟩) ok schedule
      (gate_slot _ g (show 1 < 5 by decide)) rfl rfl⟩

theorem monomial_rows
    (ok : HayateDeferredStages.Valid (op.request.stages.source op.proof) true)
    (schedule : Notice.RoleReader.scheduled .fused k true op.request op.proof)
    (g : Fin k)
    (point : HayateDeferredWeights.point (atQuery op (gateSlot g.val 2) 0) 18 0 = whole u z h)
    (copy : lanes (atVector op (gateSlot g.val 2) 0 0) 0 = val)
    (lo : ByteRows op (gateSlot g.val 3) 0 (halfQuery u z h false) (digits false))
    (hi : ByteRows op (gateSlot g.val 4) 0 (halfQuery u z h true) (digits true)) :
    Served (op.request.stages.source op.proof) ok true (20*g.val+17) (whole u z h) val ∧
      HayateRustDigit.Supplied g u z h .fused ok digits := by
  refine ⟨served (o := op) (s := gateSlot g.val 2) (c := 0) (i := 0) (n := 18)
    (req := ⟨[20*g.val+17],1,true⟩) ok schedule
    (gate_slot _ g (show 2 < 5 by decide)) rfl Nat.zero_lt_one point copy,?_⟩
  intro b j
  cases b
  · rw [(halves_order j).1]
    exact lo.served (req := ⟨block (20*g.val) 8,1,true⟩) ok schedule
      (gate_slot _ g (show 3 < 5 by decide)) j
      (by rw [Nat.zero_add]; exact block_at _ j.isLt) rfl
  · rw [(halves_order j).2,coefficient,← Nat.add_assoc]
    exact hi.served (req := ⟨block (20*g.val+8) 8,1,true⟩) ok schedule
      (gate_slot _ g (show 4 < 5 by decide)) j
      (by rw [Nat.zero_add]; exact block_at _ j.isLt) rfl

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
