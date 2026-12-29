module
public import FormalProof4FHE.HasteBoots.HayateStoredKey

@[expose] public section
/-!
# Physical rows from the stored NTT key

Row numbers follow the digit table, the ciphertext half and the
256-round block. The final 40 rounds are zero. Switching stores
the two halves consecutively inside a single row per digit.
-/
namespace FormalProof4FHE.HasteBoots.HayateStoredRows

open HayateLocations (side coordinate)
open HayateTransform (Index)
open HayateRadix (F)
open HayateStoredKey (Tables decode forward)
open HayatePackedBlindKey (offset offset_val)
open HayateProjection (halves halves_order)
open HayateKeyCodewords (Rows)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

def block (r : Fin 96) : Fin 3 := ⟨r.val % 3,by omega⟩
def half (r : Fin 96) : Bool := decide (3 ≤ r.val % 6)
def gadget (r : Fin 96) : Bool := decide (8 ≤ r.val / 6)
def digit (r : Fin 96) : Fin 8 := ⟨(r.val/6)%8,by omega⟩

theorem locate (r : Fin 96) :
    offset.symm r = (halves (gadget r,digit r),half r,block r) := by
  apply offset.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [offset_val]
  have h (b : Bool) (i : Fin 8) : (halves (b,i)).val = 8 * side b + i.val := by
    cases b
    · simpa [side] using (halves_order i).1
    exact (halves_order i).2
  rw [h]
  simp only [half,gadget,block,digit,side,decide_eq_true_eq]
  split_ifs <;> omega

variable (a : Tables F)

def round (r : Fin 96) (l : ℕ) := 256*(r.val%3)+l/1024

def rotation : Rows 96 := fun r l =>
  if h : round r l < 728 then
    a.rotation ⟨_,h⟩ (gadget r) (digit r) (half r) ⟨l%1024,by omega⟩
  else 0

def switching : Rows 13 := fun t l =>
  if l < 2048 then a.switching t (decide (1024 ≤ l)) ⟨l%1024,by omega⟩ else 0

theorem padded (r : Fin 96) (last : r.val % 3 = 2) (l : ℕ)
    (tail : 216 * 1024 ≤ l) : rotation a r l = 0 := by
  have out : ¬ round r l < 728 := by unfold round; omega
  exact dite_eq_right out

theorem blind : HayatePackedBlindKey.words (decode a).blind = rotation a := by
  funext r l
  simp only [HayatePackedBlindKey.words,locate,Equiv.symm_apply_apply,block,
    rotation,round,decode,forward]
  rfl

theorem index (l : ℕ) (h : l < 2^11) :
    coordinate (decide (1024 ≤ l)) ⟨l%1024,by omega⟩ = ⟨l,h⟩ := by
  apply Fin.ext
  simp only [coordinate,side,decide_eq_true_eq]
  split <;> omega

theorem key : HayatePackedSwitching.words (decode a).switching = switching a := by
  funext t l
  by_cases h : l < 2^11
  · have hl := congrArg Fin.val (index l h)
    have eq := HayatePackedSwitching.concatenated (decode a).switching t
      (decide (1024 ≤ l)) ⟨l%1024,by omega⟩
    rw [hl] at eq
    rw [eq,switching,ite_eq_left (show l < 2048 from h),decode,forward]
  simp only [HayatePackedSwitching.words,show ¬ l < 2048 from h,switching,h,
    ↓reduceDIte,↓reduceIte]

end
end FormalProof4FHE.HasteBoots.HayateStoredRows
