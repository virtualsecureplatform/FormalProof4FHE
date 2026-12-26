module
public import FormalProof4FHE.HasteBoots.WhirNativeTableLayout

@[expose] public section
/-! Direct first-match indices for canonical comparison witnesses. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeComparisonIndex
open NativeFields (Goldilocks goldilocksModulus)
open WhirHonestNativeLookup (brSizes ksSizes)
open WhirHonestNativeComparisons
open WhirHonestNativeDigits (digit flag high borrow)
noncomputable section

private theorem position {n : ℕ} (f : Fin n → List Goldilocks)
    (decode : List Goldilocks → ℕ) (inv : ∀ j, decode (f j) = j.val)
    (e : List Goldilocks) (mem : e ∈ List.ofFn f) :
    (List.ofFn f).idxOf e = decode e := by
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
  rw [List.getElem_ofFn] at h
  exact (inv _).symm.trans (congrArg decode h)

def rotationIndex (i : ℕ) (e : List Goldilocks) : ℕ :=
  if i % 9 < 4 then (e[0]?.getD 0).val + 256 * (e[1]?.getD 0).val
  else if i % 9 < 8 then (e[0]?.getD 0).val else (e[0]?.getD 0).val - 1

def switchingIndex (i : ℕ) (e : List Goldilocks) : ℕ :=
  if i = 0 then (e[0]?.getD 0).val
  else 2 * (e[0]?.getD 0).val + (e[1]?.getD 0).val

private theorem smallCast (n : ℕ) (h : n ≤ 1021) : (n : Goldilocks).val = n :=
  ZMod.val_natCast_of_lt (by unfold goldilocksModulus; omega)

theorem rotationInverse (i : Fin brSizes.length) (j : Fin (brSizes.get i)) :
    rotationIndex i.val (br i j) = j.val := by
  have h := j.isLt
  have h := h.trans_eq (br_size i)
  unfold rotationIndex br rotation
  split_ifs at * <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ZMod.val_zero, ZMod.val_one, smallCast _ (show j.val ≤ 1021 by omega),
    smallCast _ (show j.val + 1 ≤ 1021 by omega)] <;> omega

theorem switchingInverse (i : Fin ksSizes.length) (j : Fin (ksSizes.get i)) :
    switchingIndex i.val (ks i j) = j.val := by
  have h := j.isLt
  have h := h.trans_eq (ks_size i)
  unfold switchingIndex ks switching
  split_ifs at * <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, smallCast _ (show j.val ≤ 1021 by omega),
    smallCast _ (show j.val / 2 ≤ 1021 by omega),
    smallCast _ (show j.val % 2 ≤ 1021 by omega)] <;> omega

def rotationPosition (x : Goldilocks) (i : ℕ) : ℕ :=
  if i % 9 < 4 then digit x 8 (i%9) + 256 * flag x
  else if i % 9 < 8 then digit x 8 (i%9) else 1020 + flag x - high x - 1

def switchingPosition (x : Goldilocks) (i : ℕ) : ℕ :=
  if i = 0 then digit x 5 0 else 2 * digit x 5 i + borrow x i

theorem rotationFirst (x : Goldilocks) (i : Fin brSizes.length) :
    (List.ofFn (br i)).idxOf (rotEntry x i.val) = rotationPosition x i.val := by
  rw [position _ _ (rotationInverse i) _ (rotation_member x i)]
  have d := WhirHonestNativeDigits.bytes x (i.val%9)
  have b : flag x ≤ 1 := by unfold flag; split <;> decide
  have h := WhirHonestNativeDigits.check x
  have eq : (1020 : Goldilocks) - high x + flag x =
      ((1020 + flag x - high x : ℕ) : Goldilocks) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat, add_sub_right_comm]
  unfold rotEntry rotationPosition rotationIndex
  split_ifs <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,eq,smallCast _ (show digit x 8 (i.val%9) ≤ 1021 by omega),
    smallCast _ (show flag x ≤ 1021 by omega),smallCast _ h.2.2]

theorem switchingFirst (x : Goldilocks) (i : Fin ksSizes.length) :
    (List.ofFn (ks i)).idxOf (keyEntry x i.val) = switchingPosition x i.val := by
  rw [position _ _ (switchingInverse i) _ (switching_member x i)]
  have d (k : ℕ) : digit x 5 k < 32 := Nat.mod_lt _ (by decide)
  have b := WhirHonestNativeDigits.binary x i.val
  unfold keyEntry switchingPosition switchingIndex
  split_ifs <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,smallCast _ (show digit x 5 0 ≤ 1021 by have := d 0; omega),
    smallCast _ (show digit x 5 i.val ≤ 1021 by have := d i.val; omega),
    smallCast _ (show borrow x i.val ≤ 1021 by omega)]

end
end FormalProof4FHE.HasteBoots.WhirNativeComparisonIndex
