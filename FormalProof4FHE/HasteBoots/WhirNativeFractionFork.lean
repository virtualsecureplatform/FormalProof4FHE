module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAddress
public import FormalProof4FHE.HasteBoots.WhirRegisteredFork

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionFork

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open NativeTranscript (utf8)
open TranscriptFrame (encode encodeMany sized littleEndian)
open WhirDeltaParent (Parent auxTag multTag empty label context)
open WhirRegisteredFork (seedLabel)
section

/-- The registered setup has no prior or intervening frames. -/
def registered (aux mult : Digest) : Parent := ⟨[],15,aux,[],mult,by simp,by simp⟩

def upfront : Input := [1] ++ sized auxTag ++ littleEndian 8 65 ++ [15]
def commitment : Input := [1] ++ sized multTag ++ littleEndian 8 64
def counts := encode empty

def ask := encode ⟨6,label,context⟩ ++ encode ⟨2,seedLabel,littleEndian 8 64⟩

def lead (pr : Digest) :=
  let init := NativeTranscript.new (utf8 "HasteBoots framed SHAKE256 child v1") pr
  init.input ++ encode ⟨1,utf8 "child label",label⟩ ++
    encode ⟨1,utf8 "child context",context⟩ ++ [1] ++ sized (utf8 "parent seed") ++ littleEndian 8 64

theorem parent (pr aux mult : Digest) :
    (WhirDeltaParent.parent pr (registered aux mult)).input =
      upfront ++ List.ofFn aux ++ commitment ++ List.ofFn mult ++ counts := by
  have m : NativeUsizeMessage.encode 15 = [15] := by decide +kernel
  simp only [WhirDeltaParent.parent,WhirDeltaParent.frames,registered,
    List.nil_append,List.cons_append,encodeMany,
    WhirDeltaParent.upfront,WhirDeltaParent.commitment,WhirDeltaParent.codec,
    NativePrefixCodec.product,NativePrefixCodec.usize,NativeByteCodec.digest_encode,
    counts,upfront,commitment,encode,sized,m,List.length_ofFn,List.length_cons,
    List.append_assoc,List.append_nil]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionFork
