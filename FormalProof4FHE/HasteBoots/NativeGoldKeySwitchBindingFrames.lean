module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding
public import FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all Init.Data.String.Defs
@[expose] public section

/-! The actual final preflight and private-count gates bound the original
public key, proof roots and six contexts. Raw endpoint bytes retain native
field order, lazy representatives and root aliases. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames
open NativeGoldKeySwitchWire (Input)
open NativeGoldKeySwitchBinding (Bound)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)

theorem payload_length (input : Input) (contexts : Vector Digest) :
    (NativeGoldKeySwitchBinding.payload input contexts).length ≤
      236+64*(input.key.roots.val.length+contexts.val.length+input.proof.coefficients.val.length+input.proof.evaluations.val.length)+
        9*(input.accumulator.val.length+input.outputA.val.length) := by
  have key := NativeGoldSetupFrameSize.key_length input.key
  have backend := NativeUsizeMessage.encode_length 3
  have contextsSize := NativeGoldSetupFrameSize.roots_length contexts
  change ((NativePrefixCodec.vector NativeByteCodec.digest).encode contexts).length ≤ 9+64*contexts.val.length at contextsSize
  have accumulator := CheckedPcsMetadataSize.row_length input.accumulator
  have output := CheckedPcsMetadataSize.row_length input.outputA
  have body := NativeUsizeMessage.encode_length input.outputB
  have coefficients := NativeGoldSetupFrameSize.roots_length input.proof.coefficients
  have evaluations := NativeGoldSetupFrameSize.roots_length input.proof.evaluations
  unfold NativeGoldKeySwitchBinding.payload
  simp only [List.length_append,List.length_ofFn,NativeFieldWire.gold]
  omega

theorem checked_counts (parent : Transcript) (input : Input) (world : World) (bound : Bound)
    (computed : (run (NativeGoldKeySwitchBinding.binding parent input) world).run.1 = some bound) :
    bound.digits.val ≤ 64 ∧ bound.contexts.val.length = 6 ∧ input.key.roots.val.length = bound.digits.val ∧
      input.proof.coefficients.val.length = bound.digits.val+1 ∧ input.proof.evaluations.val.length = bound.digits.val+1 ∧
      input.accumulator.val.length = 2*input.key.config.n.val ∧ input.outputA.val.length = input.key.config.lwe.val := by
  have original := NativeGoldKeySwitchBinding.binding_origin parent input world bound computed
  obtain ⟨count,checked⟩ := original.1
  have front := NativeGoldKeySwitchBinding.preflight_origin input world count checked
  have same : count = bound.digits := Option.some.inj (front.2.1.symm.trans original.2.1)
  subst count
  obtain ⟨config,_,counted,_,_,_⟩ := NativeGoldKeySwitchWire.digits_spec input.key.config bound.digits original.2.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ counted).choose_spec.2.2
  have contexts := NativeGoldPbsParameters.collect_order (List.ofFn input.parameters) world bound.contexts.val original.2.2.2.1
  have contextCount : bound.contexts.val.length = 6 := by simpa only [List.length_ofFn] using contexts.length_eq.symm
  have dimensions := of_decide_eq_true front.2.2.1
  have counts := NativeGoldKeySwitchWire.privateCounts_spec input bound.digits original.2.2.1
  exact ⟨digits,contextCount,dimensions.2.2.2.1,counts.1,counts.2,dimensions.2.2.2.2.1,dimensions.2.2.2.2.2⟩

theorem binding (parent : Transcript) (input : Input) (world : World) (bound : Bound)
    (computed : (run (NativeGoldKeySwitchBinding.binding parent input) world).run.1 = some bound)
    (accumulator : input.accumulator.val.length ≤ 2048) (output : input.outputA.val.length ≤ 728) : Extends parent bound.parent := by
  have original := NativeGoldKeySwitchBinding.binding_origin parent input world bound computed
  have counts := checked_counts parent input world bound computed
  have size := payload_length input bound.contexts
  have shared : Extends parent (NativeGoldKeySwitchBinding.shared parent) :=
    NativeTranscriptExtension.absorb parent 1 (utf8 "canonical shared-comparison final key switch v1") []
      (by unfold TranscriptFrame.Valid; decide +kernel)
  rw [original.2.2.2.2]
  apply shared.trans
  apply NativeTranscriptExtension.absorb _ 1 (utf8 "packed canonical backend original key switch v1") _
  constructor
  · change (utf8 "packed canonical backend original key switch v1").length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact lt_of_le_of_lt (show (NativeGoldKeySwitchBinding.payload input bound.contexts).length ≤ 38020 by omega)
      (by decide +kernel : 38020 < TranscriptFrame.lengthLimit)

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames
