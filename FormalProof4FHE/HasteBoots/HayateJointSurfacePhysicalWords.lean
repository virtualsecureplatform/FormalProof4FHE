module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalSubmitted

@[expose] public section
/-! The six live coefficients determine the scalar in an answer. The two unused lanes contribute zero. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateGoldSix (K)
open HayateAtomic (F V)
open HayateBase (up)
open WhirProofBytes (Vec)
open WhirMultiProof (Raw baseValue)
open HayateDeferredWeights renaming point → fieldPoint, pair → fieldPair
open HayateDeferredBytes (Question)
open HayateScalarMatrix (later vector element mix)
open HayateScalarQuery (After Broadcast cube)
open HayateMatrix (Table)
open FlatMatrixFold (index index_succ_val)
open MatrixFold (Cube foldFirst)
open WhirSharedSumcheck renaming fold → stepRow, folds → foldRows
open HayateDeferredLayout (item Top expands)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

namespace Physical
variable {q : Question} {j : ℕ} {xs : List K} {phys parent : Vec Raw}

theorem projected (x : HayateLeaves.Sextic)
    (same : ∀ i : Fin 6, baseValue (item parent i.val 0) = baseValue (x i)) :
    row parent 0 = HayateLeaves.decode x := by
  refine Eq.trans ?_ (HayatePullback.projection (HayateLeaves.decode x))
  unfold row element
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < 6
  · rw [HayatePullback.lane,dite_eq_left h,HayateLeaves.coordinates,←same]
    simp only [lanes,Nat.mul_zero,Nat.zero_add]
  rw [HayatePullback.project,dite_eq_right h,zero_mul,zero_mul]

theorem first_six (parent : Vec Raw) :
    row parent 0 = HayateLeaves.decode (fun i => parent.val[i.val]?.getD 0) :=
  projected _ (fun _ => rfl)

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
