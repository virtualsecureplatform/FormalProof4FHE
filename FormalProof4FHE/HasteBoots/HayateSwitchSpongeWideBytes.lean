module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideXor

@[expose] public section
/-! Every byte of the last block is determined, including the
zero run between the delimiter and the high bit. If the markers
coincide the value after both updates is 0x9f. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Wide

variable (k : Kernel W) (t : Tail W) (s : State W) (g : Grid W) {i : ℕ}

def fillByte (n j : ℕ) : Byte :=
  if j = 135 then (if n = 135 then 159 else 128)
  else if j = n then 31 else 0

theorem pad_byte (xs : Bytes) (h : xs.length < 136) (j : ℕ) (hj : j < 136) :
    (pad xs)[j]?.getD 0 =
      if j < xs.length then xs[j]?.getD 0 else fillByte xs.length j := by
  unfold pad
  split
  · simp only [List.getElem?_append,List.getElem?_singleton,fillByte]
    split_ifs <;> first | rfl | omega
  · simp only [List.getElem?_append,List.length_append,List.length_singleton,
      List.length_replicate,List.getElem?_replicate,List.getElem?_singleton,fillByte]
    split_ifs <;> first | rfl | omega

theorem changed (clean : g i = blank i) (j : ℕ) :
    byte (fill t g i i j) =
      if j < t.len then byte (rest t i j) else fillByte t.len j := by
  have h : ¬ 135 < t.len := Nat.not_lt.mpr (Nat.le_of_lt_succ t.bound)
  simp only [fill,toggle,copied,place,put,patch,clean,blank,ite_true,Nat.zero_add,Nat.sub_zero,
    Nat.zero_le,true_and,lt_self_iff_false,ite_false,h,fillByte]
  split_ifs <;> first | rfl | omega

theorem fill_fits (clean : g i = blank i) {xs : Bytes} (n : xs.length = t.len)
    (v : Fits (rest t i) xs) : Fits (fill t g i i) (pad xs) := by
  intro j hj
  have short : xs.length < 136 := n.trans_lt t.bound
  rw [pad_length short] at hj
  rw [changed t g clean,pad_byte xs short j hj,← n]
  split
  · exact v _ ‹_›
  · rfl

theorem fill_other {j : ℕ} (h : j ≠ i) : fill t g i j = g j := by
  funext r
  simp [fill,toggle,copied,patch,place,h]

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
