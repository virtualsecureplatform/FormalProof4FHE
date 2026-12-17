module
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderClaim
import all Init.Data.String.Defs

@[expose] public section
/-! Frame the trusted WHIR descriptor and Merkle suite before the Virtual-NTT marker. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecoderPrefix
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open TranscriptFrame (Frame)
section

inductive Suite
  | shake
  | blake
  | sha

def suite : Suite → Input
  | .shake =>  [15] ++ utf8 "shake256-512-v1"
  | .blake =>  [13] ++ utf8 "blake3-512-v1"
  | .sha => [9] ++ utf8 "sha512-v1"

/-- Trusted standard-bincode descriptor, including the current grinding and blinding fields.
    Versions 1 through 5 encode the leading u32 in one byte. -/
structure Descriptor where
  version : Byte
  valid : 1 ≤ version.val ∧ version.val ≤ 5
  rest : Input
  hash : Suite

def schedule (s : String) : Frame := ⟨1,utf8 "classical challenge schedule",utf8 s⟩

def preamble (d : Digest) (v : Descriptor) : List Frame :=
  [⟨0,utf8 "protocol",utf8 "HasteBoots framed SHAKE256 v1"⟩,
   ⟨0,utf8 "application",utf8 "HasteBoots typed classical prime v1"⟩,
   ⟨0,utf8 "trusted profile",List.ofFn d⟩,
   ⟨1,utf8 "typed prime field",TranscriptFrame.littleEndian 16 NativeFields.goldilocksModulus⟩] ++
  [schedule "atomic NTT row phase v2",schedule "atomic joint projections v3",
   schedule "atomic packed zerocheck v4",schedule "atomic Brakedown columns v5"].take (v.version.val - 1) ++
  [⟨1,utf8 "classical trusted profile",v.version :: v.rest⟩,
   ⟨1,utf8 "HasteBoots merkle hash suite v1",suite v.hash⟩]

theorem digest (d : Digest) (v : Descriptor) (tail : List Frame) :
    (preamble d v ++ tail)[2]? = some ⟨0,utf8 "trusted profile",List.ofFn d⟩ := rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestDecoderPrefix
