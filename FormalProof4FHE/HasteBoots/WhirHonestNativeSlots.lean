module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeComparisons

@[expose] public section
/-! Translate the two sets of comparison requests to GKR source columns. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSlots
open NativeFields (Goldilocks)
open WhirHonestNativeDigits (digit flag borrow high)
open WhirHonestNativeComparisons (rotEntry keyEntry)
open WhirHonestNativeLookup (brSizes ksSizes)
open WhirGkrTerminal (Column)
open WhirHonestColumns (entry)
noncomputable section

def rotation (x : Fin 2 → Goldilocks) (j : Fin 18) : Goldilocks :=
  if h : j.val < 16 then digit (x ⟨j.val/8,by omega⟩) 8 (j.val%8)
  else flag (x ⟨j.val-16,by omega⟩)

def switching (x : Goldilocks) (j : Fin 25) : Goldilocks :=
  if j.val < 13 then digit x 5 j.val else borrow x (j.val-12)

def lo (h : Fin 2) (j : Fin 8) : Fin 18 := ⟨8*h.val+j.val,by omega⟩
def mark (h : Fin 2) : Fin 18 := ⟨16+h.val,by omega⟩

def side (i : Fin brSizes.length) : Fin 2 := ⟨i.val/9,by
  have : i.val < 18 := i.isLt
  omega⟩

def brColumn (i : Fin brSizes.length) : Column (Fin 18) :=
  let h := side i
  if l : i.val % 9 < 4 then
    .tuple 2 ![lo h ⟨i.val%9,by omega⟩,mark h]
  else if u : i.val % 9 < 8 then
    .tuple 1 ![lo h ⟨i.val%9,u⟩]
  else
    .affine 1020 5 ![(-1,lo h 4),(-1,lo h 5),(-1,lo h 6),(-1,lo h 7),(1,mark h)]

def ksColumn (i : Fin ksSizes.length) : Column (Fin 25) :=
  have hi : i.val < 13 := i.isLt
  if i.val = 0 then .tuple 2 ![0,13]
  else if _h : i.val = 12 then .tuple 2 ![12,24]
  else .tuple 3 ![⟨i.val,by omega⟩,⟨12+i.val,by omega⟩,⟨13+i.val,by omega⟩]

theorem low (x : Fin 2 → Goldilocks) (h : Fin 2) (j : Fin 8) :
    rotation x (lo h j) = digit (x h) 8 j.val := by
  unfold rotation lo
  rw [dite_eq_left (by dsimp; omega)]
  simp only [show (8*h.val+j.val)%8 = j.val by omega,
    show (⟨(8*h.val+j.val)/8,by omega⟩ : Fin 2) = h by ext; dsimp; omega]

theorem marked (x : Fin 2 → Goldilocks) (h : Fin 2) :
    rotation x (mark h) = flag (x h) := by
  simp [rotation,mark]

theorem br_entry (x : Fin 2 → Goldilocks) (i : Fin brSizes.length) :
    entry (rotation x) (brColumn i) = rotEntry (x (side i)) i.val := by
  unfold brColumn rotEntry
  dsimp only
  split
  · rename_i h
    simp [entry,List.ofFn_succ,low,marked]
  · rename_i h
    split
    · rename_i u
      simp [entry,List.ofFn_succ,low]
    · rename_i u
      simp [entry,Fin.sum_univ_succ,low,marked,high]
      ring

theorem ks_entry (x : Goldilocks) (i : Fin ksSizes.length) :
    entry (switching x) (ksColumn i) = keyEntry x i.val := by
  have hi : i.val < 13 := i.isLt
  by_cases z : i.val = 0
  · simp [ksColumn,keyEntry,z,entry,List.ofFn_succ,switching]
  by_cases t : i.val = 12
  · simp [ksColumn,keyEntry,t,entry,List.ofFn_succ,switching]
  have a : ¬ 12 + i.val < 13 := by omega
  have b : ¬ 13 + i.val < 13 := by omega
  simp [ksColumn,keyEntry,z,t,entry,List.ofFn_succ,switching,hi,a,b,
    show 13+i.val-12 = i.val+1 by omega]

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSlots
