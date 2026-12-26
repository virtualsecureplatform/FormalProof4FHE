module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGrowth
public import FormalProof4FHE.HasteBoots.WhirHonestAddress

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAddress
open WhirHonestNativeAllocation (equations gates)
open WhirHonestNativeProjection (Projection reg data)
open WhirHonestNativePacked (address blocks)
open WhirGkrLayout (Chain)
open WhirLiftSource (original)
open WhirJointSource (source)
open WhirLookupRegistration (Setup)
open MatrixFold (Cube)
noncomputable section

variable {s : Setup} {r : ℕ} (p : Projection s r)
    (fresh saved : Chain s equations gates)

theorem count : blocks p fresh = blocks p saved := by
  simp only [blocks,List.length_drop,PackedSumcheckSubclaim.Query.length_toList]

theorem castIndex {i j : ℕ} {x : Cube i} {y : Cube j}
    (same : HEq x y) (len : i = j) (size : 2^i = 2^j) :
    (FlatMatrixFold.index i x).cast size = FlatMatrixFold.index j y := by
  subst j
  rw [eq_of_heq same]
  rfl

/-- The challenges affect the values of the folds. The row selection
and the offset within a row are already fixed by the Boolean input. -/
theorem stable (u : Cube (s.layers+1)) :
    (address p fresh u).1.cast (count p fresh saved) = (address p saved u).1 ∧
      (address p fresh u).2 = (address p saved u).2 := by
  obtain ⟨hi,lo⟩ := WhirHonestAddress.address (p := 0)
    (original fresh (data p)) (original saved (data p)) (source (data p).shape u).1 p.depth
  unfold address
  dsimp only
  refine ⟨castIndex hi ?_ _,WhirHonestAddress.lane ?_ lo _ _ _⟩
  · rw [List.length_drop,List.length_drop]
    exact congrArg (· - p.depth) ((original fresh (data p)).length_toList.trans
      (original saved (data p)).length_toList.symm)
  · rw [List.length_take,List.length_take]
    exact congrArg (min p.depth) ((original fresh (data p)).length_toList.trans
      (original saved (data p)).length_toList.symm)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAddress
