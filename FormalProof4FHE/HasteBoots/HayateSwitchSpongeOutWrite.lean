module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOutWords

@[expose] public section
/-! The copy destination for word w is exactly [8w,8w+8) of the
chosen output lane. Both arithmetic operations and the array
projections are taken from the release body. -/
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

namespace Squeeze

variable (k : Kernel W) (s : State W) (g : Grid W) {i w : ℕ}

def address (k : Kernel W) (s : State W) (i w : ℕ) (g : Grid W) : Frame W :=
  ⟨39,[(53,.word w),(58,.word i)] ++ activeRow k s i (w+1) g,()⟩

def slot (i w : ℕ) : V W := .custom (.portion 36 i (w*8) 8)

def portion (k : Kernel W) (s : State W) (i w : ℕ) (g : Grid W) : Frame W :=
  ⟨43,[(53,.word w),(56,slot i w)] ++ activeRow k s i (w+1) g,()⟩

def loadedWord (k : Kernel W) (s : State W) (i w : ℕ) (g : Grid W) : Frame W :=
  ⟨49,[(55,slot i w),(71,.word i),(73,.word w)] ++ activeRow k s i (w+1) g,()⟩

def writing (k : Kernel W) (s : State W) (i w : ℕ) (g : Grid W) (v : V W) : Frame W :=
  ⟨51,[(55,slot i w),(69,v)] ++ activeRow k s i (w+1) g,()⟩

theorem checked (w : ℕ) (hi : i < 8) :
    Path (vm k) p (selected k s i w g) 1 (address k s i w g) := by
  intro b
  refine through 39 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem slice_eq (hi : i < 8) (hw : w < 8) :
    region 36 (grid 8 64 g) i (w*8%2^64) ((w+1)%2^64*8%2^64) = some (slot i w) := by
  rw [Nat.mod_eq_of_lt (show w*8 < 2^64 by omega),
    Nat.mod_eq_of_lt (show w+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show (w+1)*8 < 2^64 by omega),
    region_eq 36 g hi (by omega) (by omega),show (w+1)*8-w*8 = 8 by omega]
  rfl

theorem ranged (hi : i < 8) (hw : w < 8) :
    Path (vm k) p (address k s i w g) 1 (portion k s i w g) := by
  intro b
  let m := (address k s i w g).before (vm k) p b 0
  change (portion k s i w g).has (Code.resume 56 43
    ((region 36 (grid 8 64 g) i (w*8%2^64) ((w+1)%2^64*8%2^64)).map (·,m)))
  rw [slice_eq g hi hw]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem bounds (hi : i < 8) (hw : w < 8) :
    Path (vm k) p (portion k s i w g) 2 (loadedWord k s i w g) := by
  intro b
  refine through 47 hi rfl ?_
  refine through 49 hw rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def encoded (k : Kernel W) (s : State W) (i : Fin 8) (w : ℕ) := k.store (s w i)

theorem converted (hi : i < 8) (hw : w < 8) :
    Path (vm k) p (loadedWord k s i w g) 1
      (writing k s i w g (bytes 8 (encoded k s ⟨i,hi⟩ w))) := by
  intro b
  let v : V W := if i < 8 then .vector 8 (words k s i) else .empty
  let m := (loadedWord k s i w g).before (vm k) p b 0
  let atWord (v : V W) := Bank.view (fun _ => .empty) (fun _ => v)
    (.index (.slot 1 0) (.fixed w 0) 0)
  have eq : atWord v = part (encoded k s ⟨i,hi⟩ w) := by
    unfold v
    rw [ite_eq_left hi]
    exact (ite_eq_left hw).trans (lookup k s hi hw)
  change (writing k s i w g _).has (Code.resume 69 51 (calls k 194 [atWord v] m))
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Squeeze

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
