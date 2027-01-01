module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalFactors
public import FormalProof4FHE.HasteBoots.HayateRustSwitching

@[expose] public section
/-! Recover the per-gate input and extraction stages on either key-switch path. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2400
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

theorem input_at (v : Version) (k : ℕ) (same : HayateStageOrder.Same) (g : Fin k) :
    (requests v false k same)[g.val]? = some ⟨block (26*g.val) 13,1,false⟩ := by
  simp only [requests,Bool.false_eq_true,ite_false,HayateStageOrder.switching,List.append_assoc]
  rw [List.getElem?_append_left (by rw [input_length]; exact g.isLt)]
  have eq := at_gate (d := 1) (fun i => [Request.mk (block (26*i) 13) 1 false])
    (fun _ => rfl) g.isLt (show 0 < 1 by decide)
  rw [Nat.one_mul,Nat.add_zero] at eq
  exact eq

def extractAt (k g : ℕ) := k + (3 + g)

theorem extract_at (v : Version) (k : ℕ) (same : HayateStageOrder.Same) (g : Fin k) :
    (requests v false k same)[extractAt k g.val]? = some ⟨[26*g.val+13],1,false⟩ := by
  simp only [extractAt,requests,Bool.false_eq_true,ite_false,HayateStageOrder.switching,
    List.append_assoc]
  rw [List.getElem?_append_right (by rw [input_length]; omega),input_length,Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp),List.length_cons,List.length_cons,List.length_cons,List.length_nil,
    Nat.add_sub_cancel_left]
  have eq := at_gate (d := 1) (fun i => [Request.mk [26*i+13] 1 false])
    (fun _ => rfl) g.isLt (show 0 < 1 by decide)
  rw [Nat.one_mul,Nat.add_zero] at eq
  exact eq

variable {pt₀ : HayateMatrix.Point 8}

theorem input_rows (ok : HayateDeferredStages.Valid (o.request.stages.source o.proof) false)
    (schedule : Notice.RoleReader.scheduled v k false o.request o.proof)
    (g : Fin k) (j : Fin 13) (point : HayateDeferredWeights.point (atQuery o g.val 0) 8 0 = pt₀)
    (value : lanes (atVector o g.val j.val 0) 0 = val) :
    Served (o.request.stages.source o.proof) ok false (26*g.val+j.val) pt₀ val :=
  served (o := o) (i := 0) (c := j.val) (s := g.val) (n := 8) (pt := pt₀) (val := val)
    (t := 26*g.val+j.val) (req := ⟨block (26*g.val) 13,1,false⟩)
    ok schedule (input_at v k (equal o.request.plan) g)
    (block_at _ j.isLt) Nat.zero_lt_one point value

theorem extract_row (ok : HayateDeferredStages.Valid (o.request.stages.source o.proof) false)
    (schedule : Notice.RoleReader.scheduled v k false o.request o.proof)
    (g : Fin k)
    (point : HayateDeferredWeights.point (atQuery o (extractAt k g.val) 0) 8 0 = pt₀)
    (value : lanes (atVector o (extractAt k g.val) 0 0) 0 = val) :
    Served (o.request.stages.source o.proof) ok false (26*g.val+13) pt₀ val :=
  served (o := o) (i := 0) (c := 0) (s := extractAt k g.val) (n := 8) (pt := pt₀) (val := val)
    (t := 26*g.val+13) (req := ⟨[26*g.val+13],1,false⟩)
    ok schedule (extract_at v k (equal o.request.plan) g)
    rfl Nat.zero_lt_one point value

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
