module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSchema
public import FormalProof4FHE.HasteBoots.WhirHonestNativePacked

@[expose] public section
/-! V13 lookup witnesses from the same PBS computation as the public claim.
Each half repeats the active coefficients, then pads blind rotation to 1024 rounds. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSources
open NativeFields (Goldilocks)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeSlots (rotation switching lo)
open WhirHonestNativeSchema (blind switchBank blind_member switch_member)
open WhirHonestNativeBanks (left right)
open WhirHonestNativeComparisons (br ks)
open WhirHonestNativePacked (Words Consistent stage)
open WhirHonestNativeJob (plan)
open WhirPbsRows (Ciphertext)
open NativeRootMessage (Digest)
open WhirOtp (Memory)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)

abbrev front := NativePublic.frontend (n := 1024) 1 x y
abbrev controls := NativePBS.controls t.key (front x y)
abbrev start := NativePBS.initial (front x y)
abbrev delta (i : ℕ) := (WhirPbsHonest.trace 8 (controls t x y) (start x y) i).1
abbrev mask := NativePBS.bias (NativeBlindRotation.run 8 (controls t x y) (start x y)) false

def atPos (k : ℕ) (h : Fin 2) : Goldilocks :=
  if k < 745472 then delta t x y (k/1024) (h.val == 1) ⟨k%1024,by omega⟩ else 0

def difference (pos : ℕ) := atPos t x y (pos % 1048576)

def nonce (pos : ℕ) : Goldilocks := -mask t x y ⟨pos%1024,by omega⟩

theorem active (i : Fin 728) (j : Fin 1024) (h : Fin 2) (l : Fin 8) :
    rotation (difference t x y (1024*i.val+j.val)) (lo h l) =
    NativeBlindRotation.digit 8 l (delta t x y i.val (h.val == 1)) j := by
  rw [WhirHonestNativeSlots.low]
  have eq : difference t x y (1024*i.val+j.val) h =
      delta t x y i.val (h.val == 1) j := by
    unfold difference
    rw [Nat.mod_eq_of_lt (by omega : 1024*i.val+j.val < 1048576)]
    unfold atPos
    rw [
      ite_eq_left (by omega),show (1024*i.val+j.val)/1024 = i.val by omega]
    exact congrArg _ (Fin.ext (by dsimp; omega))
  rw [eq]
  rfl

theorem padding (j : Fin 1048576) (h : 745472 ≤ j.val) :
    difference t x y j.val = 0 := by
  funext i
  simp [difference,atPos,Nat.mod_eq_of_lt j.isLt,show ¬ j.val < 745472 by omega]

theorem mirror (j : ℕ) : difference t x y (j + 1048576) = difference t x y j := by
  funext i
  exact congrArg (fun k => atPos t x y k i) (Nat.add_mod_right j 1048576)

theorem key_digit (j : Fin 1024) (l : Fin 13) :
    switching (nonce t x y j.val) ⟨l.val,by omega⟩ =
    NativeBlindRotation.digit 5 l (-(mask t x y)) j := by
  have eq : nonce t x y j.val = -(mask t x y j) := by
    simp [nonce,Nat.mod_eq_of_lt j.isLt]
  rw [eq]
  simp only [switching,ite_eq_left l.isLt]
  rfl

theorem duplicated (j : ℕ) : nonce t x y (j+1024) = nonce t x y j := by
  exact congrArg (fun k => -mask t x y k) (Fin.ext (Nat.add_mod_right j 1024))

variable (a : Fin 18 → Digest) (b : Fin 25 → Digest)

abbrev job := plan (blind a) (switchBank b)

def brWords : Words (left br a) (job a b).left :=
  fun i k => rotation (difference t x y (i.val * 262144 + k))

def ksWords : Words (right ks b) (job a b).right :=
  fun _ k => switching (if k < 2048 then nonce t x y k else 0)

structure Bound : Prop where
  rotation : Consistent (left br a) (job a b).left (brWords t x y a b)
  switching : Consistent (right ks b) (job a b).right (ksWords t x y a b)

def recipe (c : WhirHonestNativeConfig.Context) (h : Bound t x y a b)
    (memory first second : Memory) : WhirHonestNativeSeed.Recipe :=
  let l := stage (left br a) (job a b).left (blind a).columns
    (brWords t x y a b) h.rotation (fun _ _ => blind_member a _)
  let r := stage (right ks b) (job a b).right (switchBank b).columns
    (ksWords t x y a b) h.switching (fun _ _ => switch_member b _)
  WhirHonestNativeConfig.build c (blind a) (switchBank b) l r memory first second

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSources
