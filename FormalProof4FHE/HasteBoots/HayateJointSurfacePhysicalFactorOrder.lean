module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalAnswers

@[expose] public section
/-! Locate the two early product requests, including the preceding key input checks. -/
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

def factors (b : Bool) := if b then 16 else 13

def coefficients (b : Bool) (v : Version) (k : ℕ) :=
  grouped k (spacing b v) 0 (factors b + 1)

def publicRows (b : Bool) (v : Version) (k : ℕ) :=
  block (publicRow b v k 0) (factors b)

theorem coefficient_at (v : Version) (hg : g < k) (hj : j ≤ factors b) :
    (coefficients b v k)[(factors b+1)*g+j]? = some (coefficient b v g j) := by
  unfold coefficients grouped
  rw [at_gate _ (fun _ => by simp [block]) hg (Nat.lt_succ_of_le hj)]
  exact block_at _ (Nat.lt_succ_of_le hj)

theorem public_at (v : Version) (k : ℕ) (hj : j < factors b) :
    (publicRows b v k)[j]? = some (publicRow b v k j) := block_at _ hj

theorem input_length (k : ℕ) :
    (across k fun g => [Request.mk (block (26*g) 13) 1 false]).length = k :=
  (HayateSourceOrder.length (d := 1) k _ (fun _ => rfl)).trans (one_mul k)

theorem first_stage (b : Bool) (v : Version) (k : ℕ) (same : HayateStageOrder.Same) :
    (requests v b k same)[offset b k]? = some ⟨coefficients b v k,shared k,true⟩ := by
  cases b
  · simp only [requests,Bool.false_eq_true,ite_false,HayateStageOrder.switching,offset,
      List.append_assoc]
    rw [List.getElem?_append_right (by rw [input_length]),input_length,Nat.sub_self]
    rfl
  rfl

theorem second_stage (b : Bool) (v : Version) (k : ℕ) (same : HayateStageOrder.Same) :
    (requests v b k same)[offset b k + 1]? = some ⟨publicRows b v k,shared k,false⟩ := by
  cases b
  · simp only [requests,Bool.false_eq_true,ite_false,HayateStageOrder.switching,offset,
      List.append_assoc]
    rw [List.getElem?_append_right (by rw [input_length];omega),input_length,Nat.add_sub_cancel_left]
    rfl
  rfl

end Caller.Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
