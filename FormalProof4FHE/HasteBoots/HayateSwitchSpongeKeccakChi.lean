module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakIota

@[expose] public section
/-! Finish the row updates and compose one 174-step round, with the
iteration test and the return edge to the iterator header. -/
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

theorem write1 (s : Matrix) (j : ℕ) :
    Path vm p (pending s j 5) 10 (pending s j 10) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write2 (s : Matrix) (j : ℕ) :
    Path vm p (pending s j 10) 10 (pending s j 15) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write3 (s : Matrix) (j : ℕ) :
    Path vm p (pending s j 15) 10 (pending s j 20) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write4 (s : Matrix) (j : ℕ) :
    Path vm p (pending s j 20) 8 (pending s j 24) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem finish (s : Matrix) (j : ℕ) :
    Path vm p (pending s j 24) 1 (start (nextState s (broadcast j)) (j+1)) := by
  rw [start,saved,nextState,← installed_eq s _ (le_refl 25)]
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run Code.Path

theorem store_all (s : Matrix) (j : ℕ) :
    Path vm p (moved s j 25) 53 (start (nextState s (broadcast j)) (j+1)) := by
  have a := Code.Path.trans (iota s j) (write0 s j)
  have b := Code.Path.trans (write1 s j) (write2 s j)
  have c := Code.Path.trans (write3 s j) (write4 s j)
  exact Code.Path.trans (Code.Path.trans a b) (Code.Path.trans c (finish s j))

theorem iteration (s : Matrix) {j : ℕ} (h : j < 24) :
    Path vm p (start s j) 174 (start (nextState s (rc j)) (j+1)) := by
  rw [← broadcast_eq h]
  exact Code.Path.trans (Code.Path.trans (take s h) (rotated_state s j)) (store_all s j)

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
