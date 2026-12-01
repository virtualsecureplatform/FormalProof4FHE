module
public import FormalProof4FHE.HasteBoots.NativeRootInputView
public import FormalProof4FHE.HasteBoots.NativeGoldLinearWire
import all Init.Data.String.Defs
@[expose] public section

/-! The shared structural source view recognises the literal existing native
linear frame. Exact decoding keeps source aliases and every raw relation word;
this establishes mentions, not parameter provenance or challenge freshness. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearRootView
open NativePrefixCodec (Vector)
open NativeCanonicalLookupWire (Source)
open NativeGoldLinearWire (Relations)

theorem payload (sources : NativePrefixCodec.Vector Source) (relations : Relations) :
    NativeGoldLinearMessage.codec.encode (sources,relations) = NativeGoldLinearWire.payload sources relations := rfl

theorem complete (sources : NativePrefixCodec.Vector Source) (relations : Relations) :
    NativeRootInputView.frameSources ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload sources relations⟩ = some sources.val := by
  have registry : NativeGoldLinearMessage.label ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
  have binding : NativeGoldLinearMessage.label ≠ NativeCanonicalLookupWire.label := by decide +kernel
  have batch : NativeGoldLinearMessage.label ≠ NativeTranscript.utf8 "mw batched row-code v1" := by decide +kernel
  simp only [NativeRootInputView.frameSources,ite_true,registry,binding,batch,ite_false]
  rw [←payload,NativeExactCodec.read_encode]
  rfl

theorem sound (input : InputIndexedOracle.Input) (sources : List Source)
    (parsed : NativeRootInputView.frameSources ⟨1,NativeGoldLinearMessage.label,input⟩ = some sources) :
    ∃ (keys : NativePrefixCodec.Vector Source) (relations : Relations), keys.val = sources ∧ NativeGoldLinearWire.payload keys relations = input := by
  have registry : NativeGoldLinearMessage.label ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
  have binding : NativeGoldLinearMessage.label ≠ NativeCanonicalLookupWire.label := by decide +kernel
  have batch : NativeGoldLinearMessage.label ≠ NativeTranscript.utf8 "mw batched row-code v1" := by decide +kernel
  simp only [NativeRootInputView.frameSources,ite_true,registry,binding,batch,ite_false] at parsed
  obtain ⟨data,found,same⟩ := Option.map_eq_some_iff.mp parsed
  exact ⟨data.1,data.2,same,by rw [←payload]; exact NativeExactCodec.read_sound _ _ _ found⟩

end FormalProof4FHE.HasteBoots.NativeGoldLinearRootView
