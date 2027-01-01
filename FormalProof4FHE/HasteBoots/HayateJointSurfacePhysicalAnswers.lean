module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalSides
public import FormalProof4FHE.HasteBoots.HayateRustFactorTables

@[expose] public section
/-! Recover an arbitrary lane vector from a scheduled opening slot and its actual question. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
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

def atQuery (o : Opening r) (s i : ℕ) : Question :=
  item (sub o.request.stages.claim.2.1 s) i empty

def atVector (o : Opening r) (s c i : ℕ) : Vec Raw :=
  sub (sub (sub o.request.stages.claim.2.2 s) c) i

theorem served {s : ℕ} {req : Request}
    (ok : HayateDeferredStages.Valid (o.request.stages.source o.proof) b)
    (schedule : Notice.RoleReader.scheduled v k b o.request o.proof)
    (hit : (requests v b k (equal o.request.plan))[s]? = some req)
    (column : req.tables[c]? = some t) (trial : i < req.queries)
    (point : HayateDeferredWeights.point (atQuery o s i) n 0 = pt)
    (value : lanes (atVector o s c i) 0 = val) :
    Served (o.request.stages.source o.proof) ok req.transform t pt val := by
  let u := o.request.stages.source o.proof
  have order : HayateStageView.raw u = requests v b k (equal o.request.plan) := schedule
  rw [←order,HayateStageView.raw] at hit
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.getElem_ofFn] at eq
  let slot : HayateDeferredStages.Slot u := ⟨s,by simpa only [List.length_ofFn] using lt⟩
  obtain ⟨ord,len,flag⟩ := Request.mk.inj eq
  have ord : (tables u slot).map (·.val) = req.tables := ord
  rw [←ord,List.getElem?_map] at column
  obtain ⟨idx,got,rfl⟩ := Option.map_eq_some_iff.mp column
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp got
  have inside : i < (queries u slot).val.length := len.symm ▸ trial
  unfold lanes at value
  simp only [Nat.mul_zero,Nat.zero_add] at value
  refine HayateRustLanes.serve ok slot ⟨c,hi⟩ ⟨i,inside⟩ ?_ flag ?_ value
  · exact congrArg (fun j => j.val) eq
  change HayateDeferredWeights.point (item (queries u slot) i empty) n 0 = pt at point
  rw [item,List.getElem?_eq_getElem inside] at point
  exact point

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
