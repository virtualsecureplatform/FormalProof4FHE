module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionRest
import all Init.Data.String.Defs
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Setup

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPublic

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativePrefixCodec (usize)
open WhirConcreteV13Profile (descriptor profile contexts source finalSource)
open WhirHonestNativePublic (Trusted vec)
open WhirHonestDecoderWire (Header front domain)
open NativeGoldPbsSetupWire (bitsCodec configCodec switchingCodec rootsCodec)
open TranscriptFrame (encodeMany sized littleEndian)
noncomputable section

/-- The two key root arrays are the variable parts of the profile. -/
def standard (a : Fin 16 → Digest) (b : Fin 13 → Digest) : Header :=
  ⟨WhirHonestDecoderPrefix.preamble profile descriptor,
    ⟨⟨1024,728,8,5,1,1⟩,⟨vec a (by decide),source,1024,728,8⟩,
      ⟨⟨1024,728,5,1⟩,finalSource,vec b (by decide)⟩⟩,
    vec contexts (by decide),List.length_ofFn,8⟩

def initial := encodeMany (front (standard 0 0))

def lead := initial ++ [1] ++ sized domain ++ littleEndian 8 38469 ++
    [13,4] ++ configCodec.encode (standard 0 0).setup.config ++ [16]

def middle := List.ofFn source ++
    usize.encode (standard 0 0).setup.br.polynomialSize ++
    usize.encode (standard 0 0).setup.br.rounds ++
    bitsCodec.encode (standard 0 0).setup.br.basisBits ++
    switchingCodec.encode (standard 0 0).setup.ks.config ++ List.ofFn finalSource ++ [13]

def roles := rootsCodec.encode (standard 0 0).contexts

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
theorem widths : initial.length = 884 ∧ lead.length = 981 ∧ middle.length = 144 ∧
    roles.length = 1089 := by decide +kernel

variable (a : WhirConcreteV13Key.Coins) (rs : WhirConcreteV13Setup.Roots)
    (c : WhirLogSelection.Case)

theorem headerExact (d : c.d = profile) :
    WhirHonestNativePublic.header (WhirConcreteV13Setup.trusted a rs) c = standard rs.1 rs.2 := by
  unfold WhirHonestNativePublic.header
  rw [d]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPublic
