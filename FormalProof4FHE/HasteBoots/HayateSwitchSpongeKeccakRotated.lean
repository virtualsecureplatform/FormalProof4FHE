module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakRotate

@[expose] public section
/-! Complete the three remaining rows of checked reads and rotations.
The shuffle is performed by the operands of the following χ calls. -/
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

theorem move2 (s : Matrix) (j : ℕ) :
    Path vm p (moved s j 10) 15 (moved s j 15) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,trivial⟩

theorem move3 (s : Matrix) (j : ℕ) :
    Path vm p (moved s j 15) 15 (moved s j 20) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem move4 (s : Matrix) (j : ℕ) :
    Path vm p (moved s j 20) 15 (moved s j 25) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run Code.Path

theorem rotated_state (s : Matrix) (j : ℕ) :
    Path vm p (active s j) 119 (moved s j 25) := by
  have a := Code.Path.trans (parities s j) (differences s j)
  have b := Code.Path.trans (move0 s j) (move1 s j)
  have c := Code.Path.trans (move2 s j) (move3 s j)
  exact Code.Path.trans (Code.Path.trans a b) (Code.Path.trans c (move4 s j))

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
