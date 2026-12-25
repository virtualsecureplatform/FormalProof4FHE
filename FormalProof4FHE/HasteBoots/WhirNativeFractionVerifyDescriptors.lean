module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyIssued
public import FormalProof4FHE.HasteBoots.WhirRegisteredFork
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyDescriptors
open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open TranscriptFrame (encode_length littleEndian_length)
open NativeTranscript (absorb)
open WhirRegisteredFork
noncomputable section

set_option maxRecDepth 8192

theorem scalarSize :
    (NativeExtensionRequest.prepare
      (TypedFieldRequest.prepare ⟨[],fun _ => 0⟩ .scalar) 4 7).input.length = 1158 := by
  simp only [NativeExtensionRequest.prepare,TypedFieldRequest.prepare,
    NativeTranscript.appendBytes,absorb,List.length_append,encode_length,List.length_nil,
    NativeExtensionDescriptor.descriptor,NativeExtensionDescriptor.tableBytes_length]
  decide +kernel

theorem identitySize : WhirRegisteredFork.identity.length = 1182 := by
  simp only [WhirRegisteredFork.identity,NativeExtensionRequest.prepare,
    NativeTranscript.appendBytes,absorb,List.length_append,encode_length,List.length_nil,
    NativeExtensionDescriptor.descriptor,NativeExtensionDescriptor.tableBytes_length,
    littleEndian_length]
  decide +kernel

theorem gateHeadSize (pr : Digest) : (lead pr).length = 349 := by
  simp only [lead,NativeTranscript.new,absorb,List.length_append,encode_length,List.length_nil,
    List.length_ofFn,littleEndian_length]
  decide +kernel

theorem lookupHeadSize (pr : Digest) : (WhirNativeFractionFork.lead pr).length = 363 := by
  simp only [WhirNativeFractionFork.lead,NativeTranscript.new,absorb,List.length_append,
    encode_length,List.length_nil,List.length_ofFn,littleEndian_length]
  decide +kernel

theorem commonSize : reply.length = 37 ∧ checkpoint.length = 34 ∧ receipt.length = 57 ∧
    ask.length = 112 ∧ WhirNativeFractionFork.ask.length = 126 := by decide +kernel

theorem headerSize : WhirNativeFractionFork.upfront.length = 62 ∧
    WhirNativeFractionFork.commitment.length = 56 ∧ WhirNativeFractionFork.counts.length = 49 := by
  decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyDescriptors
