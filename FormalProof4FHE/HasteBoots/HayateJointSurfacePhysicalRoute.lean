module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalFold

@[expose] public section
/-! Identify the physical high-variable fold with each rotation contribution and the one-row key contribution. -/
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
open HayateLocations (Version)
open HayateLookupRoutes (mainSlots keySlots)
open HayateGeometryLayout (layout)
open Feedback (contribution)
open HayateStack (roundOuter)
variable {v : Version} {k e : ℕ}

def expanded (phys : Vec Raw) (n : ℕ) : V :=
  if n < 8 then if n % 4 < 3 then lanes phys (n % 4) else 0 else 0

theorem duplicated (phys : Vec Raw) (c : Cube 3) :
    expands (HayateGeometryLayout.layout true) phys c = expanded phys (index 3 c).val := by
  funext i
  have size : (index 3 c).val < 8 := (index 3 c).isLt
  simp only [expands,HayateGeometryLayout.lookup,HayateLocations.stored,expanded,
    ite_eq_left size,ite_true,zero_add]
  split_ifs
  · simp only [Option.map_some,HayateLookupWire.index_of_lt (show (index 3 c).val % 4 < 2^64 by omega)]
    rfl
  rfl

theorem zero : element 0 = 0 := by
  simp [element,up]

theorem rotation (i : Fin 18) (g : Fin k) {a : Fin (k*54) → K}
    (form : Broadcast q ((roundOuter e).point xs)) (size : ((roundOuter e).point xs).length = 21)
    (top : Top q (HayateGeometryLayout.layout true) phys parent)
    (used : ∀ b : Fin 3, a (mainSlots k (g,i,b)) = row phys b.val) :
    row parent 0 = contribution (HayateLookupRoutes.main v k) (roundOuter e) 18 xs a i g.val := by
  rw [high form size top _ (duplicated phys),contribution]
  congr 2
  funext n
  simp only [Function.comp_apply,expanded,HayateLookupRoutes.main,dite_eq_left g.isLt]
  split
  · split
    · exact (used ⟨_,by assumption⟩).symm
    exact zero
  exact zero

theorem switching (i : Fin 25) (g : Fin k) {a : Fin (k*25) → K}
    (size : ((HayateStack.switching e).point xs).length = 11)
    (used : a (keySlots k (g,i)) = row parent 0) :
    row parent 0 = contribution (HayateLookupRoutes.key v k)
      (HayateStack.switching e) 11 xs a i g.val := by
  rw [contribution,List.drop_eq_nil_of_le size.le]
  simp only [foldRows,HayateLookupRoutes.key,dite_eq_left g.isLt,ite_true]
  exact used.symm

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
