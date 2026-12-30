module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakSpec
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakBytes

@[expose] public section
/-! The SHAKE256 kernel on 64-bit words. It uses a 136-byte rate
and returns the first 64 bytes of the squeezed state. -/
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

def kernel : Kernel Word := ⟨0#64,decode,encode,(· ^^^ ·),f1600⟩

theorem zero_mix : kernel.ZeroMix := fun _ => BitVec.zero_xor

def shake256 := kernel.hash

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
