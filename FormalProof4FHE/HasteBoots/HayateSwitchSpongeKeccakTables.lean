module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakTruth

@[expose] public section
/-! Rotation offsets and round words in flattened x + 5y order.
Both finite tables are checked against the generating recurrences
with kernel reduction. The list of 24 constants is also checked at
the ULLBC initializer. -/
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

def offsets : List ℕ :=
  [0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14]

def constants : List ℕ :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a,
   0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
   0x8000000080008081, 0x8000000000008009, 0x000000000000008a,
   0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089,
   0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
   0x000000000000800a, 0x800000008000000a, 0x8000000080008081,
   0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Traverse the nonzero positions of the 5 by 5 state. -/
def orbit (s : ℕ × ℕ × List ℕ) (t : ℕ) : ℕ × ℕ × List ℕ :=
  let (x,y,r) := s
  (y,(2*x+3*y)%5,r.set (x+5*y) (((t+1)*(t+2)/2)%64))

theorem offsets_eq :
    (List.range 24).foldl orbit (1,0,List.replicate 25 0) = (1,0,offsets) := by
  decide +kernel

/-- One step of the eight-bit shift register in little-endian bit order.
The taps at positions 0, 4, 5 and 6 give the feedback mask 0x71. -/
def lfsr (r : ℕ) : ℕ :=
  ((2*r)%256) ^^^ (if r.testBit 7 then 0x71 else 0)

def roundBit (s : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  (lfsr s.1, s.2 + (s.1 % 2) * 2^(2^j-1))

def generate (s : ℕ × List ℕ) (_ : ℕ) : ℕ × List ℕ :=
  let (r,c) := (List.range 7).foldl roundBit (s.1,0)
  (r,s.2 ++ [c])

theorem constants_eq : ((List.range 24).foldl generate (1,[])).2 = constants := by
  decide +kernel

theorem length_constants : constants.length = 24 := rfl

def rc (j : ℕ) : ℕ := constants[j]?.getD 0

theorem rc_fits : ∀ j : Fin 24, rc j.val < 2^64 := by decide +kernel

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
