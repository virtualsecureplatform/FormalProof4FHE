module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakRotated
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakStores

@[expose] public section
/-! The first result includes ι. The pending index was checked
before the store. Subsequent χ calls use only saved temporaries. -/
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

def pending (s : Matrix) (j n : ℕ) : Frame Word :=
  ⟨254+4*n,[(1,.ptr 423),(4,iter (j+1)),(423,installed s (broadcast j) n),
    (272+6*n,.word n),
    (if n = 0 then 264 else 268+6*n,simd (updated s (broadcast j) n))] ++
    rotations s,()⟩

theorem iota (s : Matrix) (j : ℕ) :
    Path vm p (moved s j 25) 4 (pending s j 0) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write0 (s : Matrix) (j : ℕ) :
    Path vm p (pending s j 0) 10 (pending s j 5) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
