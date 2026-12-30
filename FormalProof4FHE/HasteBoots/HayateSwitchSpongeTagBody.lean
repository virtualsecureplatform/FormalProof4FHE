module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagPad
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeFits

@[expose] public section
/-! The entire rate block in every completed row is the padded
Merkle message. A later iteration preserves all completed rows. -/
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

namespace Tag

variable (k : Kernel W) (x : Request) (g : Grid W) {i j : ℕ}

open TranscriptFrame (littleEndian littleEndian_length)

def message (x : Request) (j : ℕ) := WhirMultiProof.node x.level (address x j) (x.pair j)
def padded (x : Request) (j : ℕ) : Bytes := message x j ++ [31,128]

theorem length (x : Request) (j : ℕ) : (padded x j).length = 136 := by
  simp [padded,message,WhirMultiProof.node_length]

theorem filled (j : ℕ) : Fits (fill x g j j) (padded x j) := by
  have one := Fits.place_eq (a := 0) (g := g) (j := j) (Fits.nil _) (.word 1) rfl
  have two := Fits.place_eq (a := 1) one (.word x.level) rfl
  have six := Fits.patch_eq (a := 2) (n := 4) two
    (Fits.values_ok (littleEndian 4 (address x j))) rfl (littleEndian_length _ _)
  have firstDone := Fits.patch_eq (a := 6) (n := 64) six (Fits.selected (x.pair j).1)
    (by simp [littleEndian_length]) List.length_ofFn
  have secondDone := Fits.patch_eq (a := 70) (n := 64) firstDone (Fits.selected (x.pair j).2)
    (by simp [littleEndian_length]) List.length_ofFn
  have low := Fits.place_eq (a := 134) secondDone (.word 31) (by simp [littleEndian_length])
  have all := Fits.place_eq (a := 135) low (.word 128) (by simp [littleEndian_length])
  simp only [padded,message,WhirMultiProof.node,NativeRootMessage.payload,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] at all ⊢
  exact all

theorem fill_other (hne : i ≠ j) : fill x g j i = g i := by
  funext r
  simp [fill,final,spaced,right,left,header,head,tag,patch,place,hne]

def rows (x : Request) : ℕ → Grid W
  | 0 => blank
  | j+1 => fill x (rows x j) j

theorem good (hi : i < j) : Fits (rows (W := W) x j i) (padded x i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [rows]
    by_cases h : i = j
    · subst i
      exact filled x _ j
    · rw [fill_other x _ h]
      exact ih (by omega)

attribute [local irreducible] Code.Path Code.evaluate
theorem constructed (hj : j ≤ 8) :
    Path (vm k) p (loop k x blank 0) (j*24) (loop k x (rows x j) j) := by
  induction j with
  | zero =>
    unfold Code.Path
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    rw [Nat.succ_mul,rows]
    exact Code.Path.trans (ih (by omega)) (row k x _ hj)

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
