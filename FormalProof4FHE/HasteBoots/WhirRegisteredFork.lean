module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Profile
public import FormalProof4FHE.HasteBoots.WhirForkVerifier

@[expose] public section
/-! Fixed sections around the two variable digests of the registered child. -/
namespace FormalProof4FHE.HasteBoots.WhirRegisteredFork
open InputIndexedOracle (Input)
open NativeTranscript (utf8)
open NativeRootMessage (Digest)
open WhirAuxFork (label context)
open TranscriptFrame (encode sized littleEndian)

def seedLabel := utf8 "classical child seed"
def identityLabel := utf8 "typed extension identity"
def ask := encode ⟨6,label,context⟩ ++ encode ⟨2,seedLabel,littleEndian 8 64⟩
def reply : Input := [3] ++ sized seedLabel ++ littleEndian 8 64
def checkpoint := encode ⟨8,utf8 "parent checkpoint",[]⟩
def lead (pr : Digest) :=
  let init := NativeTranscript.new (utf8 "HasteBoots framed SHAKE256 child v1") pr
  init.input ++ encode ⟨1,utf8 "child label",label⟩ ++
    encode ⟨1,utf8 "child context",context⟩ ++ [1] ++ sized (utf8 "parent seed") ++ littleEndian 8 64
def identity :=
  (NativeExtensionRequest.prepare ⟨[],fun _ => 0⟩ 4 7).input ++
    encode ⟨4,identityLabel,littleEndian 16 NativeFields.goldilocksModulus ++ littleEndian 8 0⟩
def receipt : Input :=
  [5] ++ sized identityLabel ++ littleEndian 8 80 ++ littleEndian 16 0

end FormalProof4FHE.HasteBoots.WhirRegisteredFork
