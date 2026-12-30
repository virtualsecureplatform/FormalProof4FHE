module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakTables

@[expose] public section
/-! A single-lane Keccak-f[1600] specification. The state is flattened
in x + 5y order. The inverse shuffle is checked in both directions. -/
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

namespace Keccak

def column (s : Lane Word) (x : ℕ) : Word :=
  s (Fin.ofNat 25 x) ^^^ s (Fin.ofNat 25 (x+5)) ^^^ s (Fin.ofNat 25 (x+10)) ^^^
  s (Fin.ofNat 25 (x+15)) ^^^ s (Fin.ofNat 25 (x+20))

def delta (s : Lane Word) (x : ℕ) : Word :=
  column s ((x+4)%5) ^^^ (column s ((x+1)%5)).rotateLeft 1

def theta (s : Lane Word) (q : ℕ) : Word :=
  s (Fin.ofNat 25 q) ^^^ delta s (q%5)

def rotated (s : Lane Word) (q : ℕ) : Word :=
  if q = 0 then theta s q else (theta s q).rotateLeft (offsets[q]?.getD 0)

theorem rotated_eq (s : Lane Word) (q : ℕ) :
    rotated s q = (theta s q).rotateLeft (offsets[q]?.getD 0) := by
  unfold rotated
  split
  · subst q
    change _ = (theta s 0).rotateLeft 0
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [BitVec.getElem_rotateLeft]
  · rfl

/-- Destination (y, 2x+3y) for a source word (x,y). -/
def destination (q : ℕ) := q/5 + 5*((2*(q%5) + 3*(q/5))%5)

def source (x y : ℕ) := (x + 3*y)%5 + 5*x

theorem shuffle_eq : ∀ q : Fin 25,
    let j := destination q.val
    j < 25 ∧ source (j%5) (j/5) = q.val := by decide +kernel

theorem inverse_eq : ∀ j : Fin 25,
    let q := source (j.val%5) (j.val/5)
    q < 25 ∧ destination q = j.val := by decide +kernel

def piWord (s : Lane Word) (x y : ℕ) : Word := rotated s (source x y)

def chi (s : Lane Word) (x y : ℕ) : Word :=
  piWord s x y ^^^ (~~~(piWord s ((x+1)%5) y) &&& piWord s ((x+2)%5) y)

def round (s : Lane Word) (c : ℕ) : Lane Word := fun q =>
  let a := chi s (q.val%5) (q.val/5)
  if q.val = 0 then a ^^^ BitVec.ofNat 64 c else a

def f1600 (s : Lane Word) : Lane Word := constants.foldl round s

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
