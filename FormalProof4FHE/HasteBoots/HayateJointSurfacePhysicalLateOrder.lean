module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalKeyProof
public import FormalProof4FHE.HasteBoots.HayateRustGateFold

@[expose] public section
/-! Locate the later rotation calls and read all trials in one registered column. -/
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

/-- A pair of lists read at one physical column, in challenge order. -/
structure Recorded (o : Opening r) (s c d : ℕ) (pts : List (HayateMatrix.Point n))
    (vals : List V) : Prop where
  size : pts.length = d
  count : vals.length = d
  queries : ∀ i p, pts[i]? = some p →
    HayateDeferredWeights.point (atQuery o s i) n 0 = p
  values : ∀ i v, vals[i]? = some v → lanes (atVector o s c i) 0 = v

theorem Recorded.served {pts : List (HayateMatrix.Point n)} {vals : List V}
    (rec : Recorded o s c d pts vals)
    (ok : HayateDeferredStages.Valid (o.request.stages.source o.proof) true)
    (schedule : Notice.RoleReader.scheduled v k true o.request o.proof)
    (hit : (requests v true k (equal o.request.plan))[s]? = some req)
    (column : req.tables[c]? = some t) (trials : req.queries = d) :
    List.Forall₂ (Served (o.request.stages.source o.proof) ok req.transform t) pts vals := by
  refine List.forall₂_of_length_eq_of_get (rec.size.trans rec.count.symm) ?_
  intro i a b
  exact Caller.Physical.served (o := o) (i := i) (c := c) (s := s) (n := n) (req := req)
    ok schedule hit column (by rw [trials,←rec.size]; exact a)
    (rec.queries i _ (List.getElem?_eq_getElem a))
    (rec.values i _ (List.getElem?_eq_getElem b))

def gateSlot (g i : ℕ) := 3 + (5*g+i)

theorem gate_slot (same : HayateStageOrder.Same) (g : Fin k) (hj : j < 5) :
    (requests .fused true k same)[gateSlot g.val j]? = (fusedGate g.val)[j]? := by
  rw [gateSlot,Nat.add_comm 3]
  exact at_gate (d := 5) fusedGate (fun _ => rfl) g.isLt hj

theorem grouped_at (g : Fin k) (a start : ℕ) (hj : j < d) :
    (grouped k a start d)[d*g.val+j]? = some (a*g.val+start+j) := by
  unfold grouped
  rw [at_gate _ (fun _ => by simp [block]) g.isLt hj]
  exact block_at _ hj

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
