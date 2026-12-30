module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakTruth

@[expose] public section
/-! Little-endian loading and serialization at the u64 boundary.
Byte 0 occupies bits 0 through 7. -/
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

def octets (x : Chunk) (j : Fin 8) : BitVec 8 := BitVec.ofFin (x j)

def decode (x : Chunk) : Word :=
  octets x 7 ++ octets x 6 ++ octets x 5 ++ octets x 4 ++
  octets x 3 ++ octets x 2 ++ octets x 1 ++ octets x 0

def encode (a : Word) : Chunk := fun j => (a.extractLsb' (j.val*8) 8).toFin

theorem decode_encode (a : Word) : decode (encode a) = a := by
  simp only [decode,octets,encode,BitVec.ofFin_toFin]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

theorem encode_decode (x : Chunk) : encode (decode x) = x := by
  funext j
  fin_cases j <;> unfold encode decode
  all_goals
    repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    first
    | exact congrArg BitVec.toFin BitVec.extractLsb'_append_eq_right
    | exact congrArg BitVec.toFin BitVec.extractLsb'_eq_self

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
