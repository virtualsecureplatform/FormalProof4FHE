module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimePass

@[expose] public section
/-! Transport the scalar list model to intervals in the
same allocation. A recursive call sees the exact sublist, and the
second half is independent of every store to the first. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

def wordAt (v : List Word) : Row := fun i => v[i]?.getD 0
def window (b n : ℕ) (x : Row) := (List.range n).map fun i => x (b+i)
def patch (b n : ℕ) (x : Row) (v : List Word) : Row := fun i =>
  if b ≤ i ∧ i < b+n then wordAt v (i-b) else x i

variable {b n i : ℕ} {x : Row} {y z : List Word}

theorem window_length (b n : ℕ) (x : Row) : (window b n x).length = n := by
  simp [window]

theorem window_read (h : i < n) : wordAt (window b n x) i = x (b+i) := by
  rw [wordAt,window,List.getElem?_map,List.getElem?_range h]
  rfl

theorem window_words (v : List Word) : window 0 v.length (wordAt v) = v := by
  refine List.ext_getElem (window_length ..) fun i _ h => ?_
  simp [window,wordAt,List.getElem?_eq_getElem h]

theorem patch_inside (h : i < n) : patch b n x y (b+i) = wordAt y i := by
  simp [patch,h]

theorem patch_outside (b n : ℕ) (x : Row) (y : List Word) :
    outside x (patch b n x y) b n := by
  intro j e
  unfold patch
  split <;> first | rfl | omega

theorem patch_window (b n : ℕ) (x : Row) : patch b n x (window b n x) = x := by
  funext i
  unfold patch
  split
  · rw [window_read (by omega),Nat.add_sub_of_le (by omega)]
  · rfl

theorem window_patch (hy : y.length = n) : window b n (patch b n x y) = y := by
  refine List.ext_getElem ((window_length ..).trans hy.symm) fun i _ h => ?_
  simp only [window,List.getElem_map,List.getElem_range]
  rw [patch_inside (by omega)]
  exact congrArg (fun v : Option Word => v.getD 0) (List.getElem?_eq_getElem h)

theorem patch_twice (b n : ℕ) (x : Row) (y z : List Word) :
    patch b n (patch b n x y) z = patch b n x z := by
  funext j
  unfold patch
  split <;> rfl

theorem window_left (b n : ℕ) (x : Row) :
    window b n x = (window b (2*n) x).take n := by
  refine List.ext_getElem (by rw [List.length_take,window_length,window_length]; omega)
    fun i _ _ => ?_
  simp [window]

theorem window_right (b n : ℕ) (x : Row) :
    window (b+n) n (patch b n x y) = (window b (2*n) x).drop n := by
  refine List.ext_getElem (by rw [List.length_drop,window_length,window_length]; omega)
    fun i _ _ => ?_
  simp only [window,List.getElem_map,List.getElem_range,List.getElem_drop]
  rw [← patch_outside b n x y _ (by omega),Nat.add_assoc]

theorem patch_halves (hy : y.length = n) :
    patch (b+n) n (patch b n x y) z = patch b (2*n) x (y++z) := by
  funext i
  by_cases e : b ≤ i ∧ i < b+n
  · unfold patch
    rw [ite_eq_right (by omega),ite_eq_left e,ite_eq_left (by omega)]
    simp only [wordAt,List.getElem?_append_left (show i-b < y.length by omega)]
  by_cases f : b+n ≤ i ∧ i < b+n+n
  · unfold patch
    rw [ite_eq_left f,ite_eq_left (by omega)]
    rw [wordAt,wordAt,List.getElem?_append_right (by omega),hy,Nat.sub_sub]
  unfold patch
  rw [ite_eq_right f,ite_eq_right e,ite_eq_right (by omega)]

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
