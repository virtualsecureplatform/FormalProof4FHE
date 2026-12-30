module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeFits

@[expose] public section
/-! Word at a byte offset and the temporary array of eight words.
Both SHAKE input routines construct a vector by filling this array
one lane at a time before a single unaligned load. -/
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

def window (f : Store W) (a : ℕ) : Store W := fun b => f (a+b)

def chunk (f : Store W) (a : ℕ) := bits (window f a)

def gathered (k : Kernel W) (g : Grid W) (a : ℕ) : Vector W :=
  fun i => k.load (chunk (g i.val) a)

def working (g : Grid W) (a j : ℕ) : Store W :=
  fun i => if i < j then part (chunk (g i) a) else .word 0

def writeWord (s : State W) (w : ℕ) (v : Vector W) : State W :=
  fun q => if q = w then v else s q

theorem region_word {n a b : ℕ} {f : Store W} (h : a+8 = b) (hb : b ≤ n) :
    regionAt n f a b = some (.vector 8 (window f a)) := by
  rw [regionAt,ite_eq_left ⟨by omega,hb⟩,show b-a = 8 by omega]
  rfl

theorem working_start (g : Grid W) (a : ℕ) :
    working g a 0 = fun _ => .word 0 := by
  funext i
  simp [working]

theorem working_step (g : Grid W) (a i : ℕ) :
    working g a (i+1) = put (working g a i) i (part (chunk (g i) a)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [working,put]
  · simp [working,put,h,show j < i+1 ↔ j < i by omega]

theorem load_end (k : Kernel W) (g : Grid W) (a : ℕ) :
    load k (working g a 8) = gathered k g a := by
  funext i
  rw [load,working,ite_eq_left i.isLt]
  rfl

theorem replace_vec {n i : ℕ} (f : Store W) (v : V W) (hi : i < n) :
    (Cell.vector n f).replace [i] v = Cell.vector n (put f i v) := by
  simp only [Cell.replace,hi,ite_true]
  rfl

theorem replace_packed {w : ℕ} (s : State W) (v : Vector W) (hw : w < 25) :
    (packed s).replace [w] (simd v) = packed (writeWord s w v) := by
  rw [packed,replace_vec _ _ hw,packed]
  congr 1
  funext i
  by_cases h : i = w <;> simp [put,writeWord,h]

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
