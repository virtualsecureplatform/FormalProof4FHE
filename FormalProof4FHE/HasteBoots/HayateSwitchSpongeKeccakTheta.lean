module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakStart

@[expose] public section
/-! The two xor3 calls for each column and the five rotated
neighbor differences. All 25 reads and their checks are included. -/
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

def base (s : Matrix) (j : ℕ) : Live (Data Word) :=
  (9,.word (rc j)) :: saved s (j+1)

def columns (s : Matrix) : Live (Data Word) :=
  [(10,simd fun l => column (lane s l) 0),
   (27,simd fun l => column (lane s l) 1),
   (44,simd fun l => column (lane s l) 2),
   (61,simd fun l => column (lane s l) 3),
   (78,simd fun l => column (lane s l) 4)]

def deltas (s : Matrix) : Live (Data Word) :=
  [(95,simd fun l => delta (lane s l) 0),
   (99,simd fun l => delta (lane s l) 1),
   (103,simd fun l => delta (lane s l) 2),
   (107,simd fun l => delta (lane s l) 3),
   (111,simd fun l => delta (lane s l) 4)]

def parity (s : Matrix) (j : ℕ) : Frame Word :=
  ⟨78,columns s ++ base s j,()⟩

def shifts (s : Matrix) (j : ℕ) : Frame Word :=
  ⟨98,deltas s ++ base s j,()⟩

variable (s : Matrix) (j : ℕ)

theorem parities : Path vm p (active s j) 35 (parity s j) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem differences : Path vm p (parity s j) 10 (shifts s j) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
