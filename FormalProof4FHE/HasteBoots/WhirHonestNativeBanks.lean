module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeProjection

@[expose] public section
/-! Pack the two source banks into the standalone stage allocations at width four. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeBanks
open NativeRootMessage (Digest)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks keys)
open WhirHonestNativeProjection (Projection)
open WhirLookupLayout (Req)
open WhirStageWeights (usable)
noncomputable section

variable (b : Tables brSizes) (z : Tables ksSizes)

def left (roots : Fin 18 → Digest) : Projection (br b) 186 where
  vars := 19
  size := rfl
  depth := 16
  low := by decide
  width := le_rfl
  slots := 18
  nonempty := by decide
  roots := roots
  capacity := by
    have h : WhirGkrTerminal.start (br b) ≤ 21504 :=
      WhirHonestNativeLookup.split b (fun _ _ => [])
    exact (Nat.add_le_add_right h _).trans (by decide)
  col := fun i => ⟨i.val,by
    have h : (keys b).length = 18 := List.length_ofFn
    exact i.isLt.trans_le h.le⟩
  alloc := WhirHonestNativeBook.left
  fit := by decide

def right (roots : Fin 25 → Digest) : Projection (ks z) 25 where
  vars := 9
  size := rfl
  depth := 9
  low := le_rfl
  width := by decide
  slots := 25
  nonempty := by decide
  roots := roots
  capacity := (Nat.add_le_add_right (WhirHonestNativeLookup.endAt z) _).trans (by decide)
  col := fun i => ⟨i.val,by
    have h : (keys z).length = 13 := List.length_ofFn
    exact i.isLt.trans_le (h.le.trans (by decide))⟩
  alloc := WhirHonestNativeBook.right
  fit := by decide

def range (sizes : List ℕ) : Tables sizes := fun _ i => [(i.val : NativeFields.Goldilocks)]

theorem contains {sizes : List ℕ} (pos : ∀ i, 0 < sizes.get i)
    (i : Req (keys (range sizes))) : [0] ∈ ((keys (range sizes)).get i).table := by
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp (List.get_mem (keys (range sizes)) i)
  rw [← eq]
  apply List.mem_ofFn.mpr
  exact ⟨⟨0,pos j⟩,by simp [range]⟩

theorem blind (i : Req (keys (range brSizes))) :
    [0] ∈ ((keys (range brSizes)).get i).table :=
  contains (sizes := brSizes) (by decide) i

theorem switch (i : Req (keys (range ksSizes))) :
    [0] ∈ ((keys (range ksSizes)).get i).table :=
  contains (sizes := ksSizes) (by decide) i

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeBanks
