module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakTheta

@[expose] public section
/-! The 25 temporary registers in source order for ρ and π.
The origin skips rotation. The other 24 each run their specialized
helper on a single XOR result. -/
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

def rotations (s : Matrix) : Live (Data Word) :=
  [(115,simd fun l => rotated (lane s l) 0),
   (120,simd fun l => rotated (lane s l) 1),
   (126,simd fun l => rotated (lane s l) 2),
   (132,simd fun l => rotated (lane s l) 3),
   (138,simd fun l => rotated (lane s l) 4),
   (144,simd fun l => rotated (lane s l) 5),
   (150,simd fun l => rotated (lane s l) 6),
   (156,simd fun l => rotated (lane s l) 7),
   (162,simd fun l => rotated (lane s l) 8),
   (168,simd fun l => rotated (lane s l) 9),
   (174,simd fun l => rotated (lane s l) 10),
   (180,simd fun l => rotated (lane s l) 11),
   (186,simd fun l => rotated (lane s l) 12),
   (192,simd fun l => rotated (lane s l) 13),
   (198,simd fun l => rotated (lane s l) 14),
   (204,simd fun l => rotated (lane s l) 15),
   (210,simd fun l => rotated (lane s l) 16),
   (216,simd fun l => rotated (lane s l) 17),
   (222,simd fun l => rotated (lane s l) 18),
   (228,simd fun l => rotated (lane s l) 19),
   (234,simd fun l => rotated (lane s l) 20),
   (240,simd fun l => rotated (lane s l) 21),
   (246,simd fun l => rotated (lane s l) 22),
   (252,simd fun l => rotated (lane s l) 23),
   (258,simd fun l => rotated (lane s l) 24)]

/-- The prefix of rotations through word n-1 is already stored. -/
def moved (s : Matrix) (j n : ℕ) : Frame Word :=
  ⟨96+6*n,(rotations s).take n ++ deltas s ++ base s j,()⟩

theorem move0 (s : Matrix) (j : ℕ) :
    Path vm p (shifts s j) 14 (moved s j 5) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem move1 (s : Matrix) (j : ℕ) :
    Path vm p (moved s j 5) 15 (moved s j 10) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,trivial⟩

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
