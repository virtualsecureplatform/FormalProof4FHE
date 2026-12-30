module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideCopy

@[expose] public section
/-! Both markers are XORs into the current byte. The second write
reads the updated array. This order matters for a 135-byte suffix. -/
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

def lookup (g : Grid W) (i j : ℕ) : V W :=
  match (if i < 8 then Cell.vector 136 (g i) else Cell.empty), (Cell.word j : V W) with
  | .vector n f,.word a => if a < n then f a else .empty
  | _,_ => .empty

def toggle (g : Grid W) (i j c : ℕ) :=
  place g i j (Cell.binary .bitXor (g i j) (.word c))

theorem toggle_eq {j c : ℕ} (hi : i < 8) (hj : j < 136) :
    (grid 8 136 g).replace [i,j] (Cell.binary .bitXor (lookup g i j) (.word c)) =
      grid 8 136 (toggle g i j c) := by
  simp only [lookup,hi,hj,ite_true]
  exact replace_grid g _ hi hj

theorem checkMarker (hi : i < 8) :
    Path (vm k) p (writing t s g i 66) 2
      (writing t s g i 82 [(100,.word i),(102,.word t.len)]) := by
  intro b
  refine through 74 hi rfl ?_
  refine through 82 t.bound rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem mark (hi : i < 8) :
    Path (vm k) p (writing t s g i 82 [(100,.word i),(102,.word t.len)]) 2
      (writing t s (toggle g i t.len 31) i 100 [(104,.word i),(106,.word 135)]) := by
  intro b
  refine through 90 hi rfl ?_
  interval_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,toggle_eq g (c := 31) hi t.bound,rfl,trivial⟩

theorem writeLast (hi : i < 8) :
    Path (vm k) p (writing t s g i 100 [(104,.word i),(106,.word 135)]) 1
      (padding t s (toggle g i 135 128) (i+1)) := by
  intro b
  interval_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,toggle_eq g (c := 128) hi (j := 135) (by decide),rfl,trivial⟩

def fill (t : Tail W) (g : Grid W) (i : ℕ) :=
  toggle (toggle (copied t g i) i t.len 31) i 135 128

theorem writeRow (hi : i < 8) :
    Path (vm k) p (padding t s g i) 12 (padding t s (fill t g i) (i+1)) :=
  (((rowCopy k t s g hi).trans (checkMarker k t s _ hi)).trans (mark k t s _ hi)).trans
    (writeLast k t s _ hi)

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
