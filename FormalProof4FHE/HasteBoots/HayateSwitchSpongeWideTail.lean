module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideDirect

@[expose] public section
/-! The false branch of the block test subtracts the running
offset from the slice length and allocates eight zeroed blocks.
Only the suffix of each message remains to be processed. -/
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

structure Tail (W : Type) where
  src : Grid W
  n : ℕ
  o : ℕ
  le : o ≤ n
  small : n < o+136

def Tail.len (t : Tail W) := t.n - t.o
theorem Tail.bound (t : Tail W) : t.len < 136 := by
  have := t.small
  unfold Tail.len
  omega

def paddingLive (t : Tail W) (s : State W) (g : Grid W) (i : ℕ) : Live (Data W) :=
  [(1,grid 8 t.n t.src),(14,packed s),(16,.word t.o),(71,.word t.len),
    (74,grid 8 136 g),(78,counter i 8)]

def padding (t : Tail W) (s : State W) (g : Grid W) (i : ℕ) : Frame W :=
  ⟨23,paddingLive t s g i,()⟩

def writing (t : Tail W) (s : State W) (g : Grid W) (i pc : ℕ)
    (extra : Live (Data W) := []) : Frame W :=
  ⟨pc,(83,.word i) :: (extra ++ paddingLive t s g (i+1)),()⟩

variable (k : Kernel W) (t : Tail W) (s : State W) (g : Grid W) {i : ℕ}

theorem stopLoop (safe : t.o+136 < 2^64) :
    Path (vm k) p (loop t.src t.n t.o s) 3 (padding t s blank 0) := by
  intro b
  rw [show 3 = 1+2 from rfl,Machine.run_add,test k _ _ safe,ite_eq_right (not_le.mpr t.small)]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,trivial⟩
  apply congrArg Cell.word
  change (t.n+2^64-t.o)%2^64 = t.n-t.o
  have := t.le
  have := t.small
  omega

def selecting (t : Tail W) (s : State W) (g : Grid W) (i : ℕ) : Frame W :=
  ⟨32,(79,.present (.word i)) :: paddingLive t s g (i+1),()⟩

theorem selectRow (hi : i < 8) :
    Path (vm k) p (padding t s g i) 2 (selecting t s g i) := by
  intro b
  refine more 78 79 27 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checkRow (hi : i < 8) :
    Path (vm k) p (selecting t s g i) 1 (writing t s g i 40 [(88,.word i)]) := by
  intro b
  refine through 40 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
