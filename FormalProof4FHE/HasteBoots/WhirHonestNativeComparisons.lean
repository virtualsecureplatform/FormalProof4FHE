module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeDigits

@[expose] public section
/-! Public comparison tables, in request order before deduplication.
The last key switch table enumerates (0,0),(0,1),...,(14,1),(15,0). -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeComparisons
open NativeFields (Goldilocks)
open WhirHonestNativeLookup (brSizes ksSizes Tables keys)
open WhirHonestNativeDigits (digit flag high bound bit borrow bytes binary check transition)
noncomputable section

def rotation (i j : ℕ) : List Goldilocks :=
  if i % 9 < 4 then
    if j < 256 then [j,0] else [0,1]
  else if i % 9 < 8 then [j] else [↑(j+1)]

def switching (i j : ℕ) : List Goldilocks :=
  if i = 0 then [j,bit j (bound 0)]
  else if i = 12 then [↑(j/2),↑(j%2)]
  else [↑(j/2),↑(j%2),bit (j/2+j%2) (bound i)]

def br : Tables brSizes := fun i j => rotation i.val j.val
def ks : Tables ksSizes := fun i j => switching i.val j.val

theorem br_size : ∀ i : Fin brSizes.length, brSizes.get i =
    if i.val % 9 < 4 then 257 else if i.val % 9 < 8 then 256 else 1021 := by decide

theorem ks_size : ∀ i : Fin ksSizes.length, ksSizes.get i =
    if i.val = 0 then 32 else if i.val = 12 then 31 else 64 := by decide

def rotEntry (x : Goldilocks) (i : ℕ) : List Goldilocks :=
  if i % 9 < 4 then [digit x 8 (i%9),flag x]
  else if i % 9 < 8 then [digit x 8 (i%9)]
  else [1020 - (high x : Goldilocks) + flag x]

def keyEntry (x : Goldilocks) (i : ℕ) : List Goldilocks :=
  if i = 0 then [digit x 5 0,borrow x 1]
  else if i = 12 then [digit x 5 i,borrow x i]
  else [digit x 5 i,borrow x i,borrow x (i+1)]

theorem rotation_member (x : Goldilocks) (i : Fin brSizes.length) :
    rotEntry x i.val ∈ List.ofFn (br i) := by
  apply List.mem_ofFn.mpr
  have small := bytes x (i.val%9)
  unfold rotEntry
  split
  · rename_i lo
    by_cases h : flag x = 0
    · exact ⟨⟨digit x 8 (i.val%9),by rw [br_size,ite_eq_left lo]; omega⟩,by
        simp [br,rotation,lo,small,h]⟩
    · have one : flag x = 1 := by unfold flag at h ⊢; split <;> split at h <;> omega
      have z := WhirHonestNativeDigits.clear x h ⟨_,lo⟩
      exact ⟨⟨256,by rw [br_size,ite_eq_left lo]; decide⟩,by
        simp [br,rotation,lo,one,show digit x 8 (i.val%9) = 0 from z]⟩
  · rename_i lo
    split
    · rename_i hi
      exact ⟨⟨digit x 8 (i.val%9),by rw [br_size,ite_eq_right lo,ite_eq_left hi]; exact small⟩,by
        simp [br,rotation,lo,hi]⟩
    · rename_i hi
      obtain ⟨a,b,c⟩ := check x
      refine ⟨⟨1020 + flag x - high x - 1,by rw [br_size,ite_eq_right lo,ite_eq_right hi]; omega⟩,?_⟩
      simp only [br,rotation,ite_eq_right lo,ite_eq_right hi,Nat.sub_add_cancel a]
      rw [Nat.cast_sub (by omega : high x ≤ 1020 + flag x),Nat.cast_add,Nat.cast_ofNat]
      rw [add_sub_right_comm]

theorem switching_member (x : Goldilocks) (i : Fin ksSizes.length) :
    keyEntry x i.val ∈ List.ofFn (ks i) := by
  apply List.mem_ofFn.mpr
  have small : digit x 5 i.val < 32 := Nat.mod_lt _ (by decide)
  have b := binary x i.val
  by_cases h : i.val = 0
  · refine ⟨⟨digit x 5 0,by rw [ks_size,ite_eq_left h]; rwa [h] at small⟩,?_⟩
    simp [ks,switching,keyEntry,h,WhirHonestNativeDigits.first]
  let j := 2 * digit x 5 i.val + borrow x i.val
  have hj : j < ksSizes.get i := by
    rw [ks_size,ite_eq_right h]
    unfold j
    split
    · rename_i eq
      have t := WhirHonestNativeDigits.last x
      rw [eq] at b ⊢
      omega
    · omega
  have div : j / 2 = digit x 5 i.val := by unfold j; omega
  have rem : j % 2 = borrow x i.val := by unfold j; omega
  refine ⟨⟨j,hj⟩,?_⟩
  simp only [ks,switching,keyEntry,ite_eq_right h,div,rem,transition x i.val]

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeComparisons
