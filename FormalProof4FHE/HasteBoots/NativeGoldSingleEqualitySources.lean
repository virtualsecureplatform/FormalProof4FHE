module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialWire
public import FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
import all Init.Data.String.Defs
@[expose] public section

/-! The original single equality request retains the parent's ordered source
mentions through shape, typed-prime and field headers. Product-shape payloads
fit native frame lengths for every original parameter object. Parent framing
and the actual coefficient-key mention remain separate obligations. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources
open NativeTranscript (Transcript)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroVerifier (Request Subclaim)
open NativeGoldSingleEqualityHistory (Header)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)

theorem usize_length (value : NativeUsizeMessage.Usize) : (NativeUsizeMessage.encode value).length ≤ 9 := by
  unfold NativeUsizeMessage.encode
  split
  · simp only [List.length_singleton]; omega
  · split
    · simp only [List.length_cons,TranscriptFrame.littleEndian_length]; omega
    · split <;> simp only [List.length_cons,TranscriptFrame.littleEndian_length] <;> omega

theorem product_shape_fits (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) :
    (NativeGoldPackedShape.shapeCodec.encode (NativeGoldMonomialWire.productShape parameters)).length < TranscriptFrame.lengthLimit := by
  rw [NativeGoldPackedShape.shape_encode]
  change (NativeUsizeMessage.encode parameters.numVariables ++ (NativeUsizeMessage.encode parameters.width ++ _)).length < _
  rw [List.length_append,List.length_append]
  have first := usize_length parameters.numVariables
  have second := usize_length parameters.width
  have tail : (NativePrefixCodec.usize.encode (NativeGoldMonomialWire.productShape parameters).numFactors ++
      (NativePrefixCodec.vector NativeGoldPackedShape.termCodec).encode (NativeGoldMonomialWire.productShape parameters).terms).length < 100 := by
    dsimp only [NativeGoldMonomialWire.productShape]
    decide +kernel
  norm_num only [TranscriptFrame.lengthLimit] at *
  omega

theorem request_extends (parent : Transcript) (shape : Shape) (request : Request)
    (header : Header parent shape request)
    (fits : (NativeGoldPackedShape.shapeCodec.encode shape).length < TranscriptFrame.lengthLimit) :
    Extends parent (fieldPhase request).pending := by
  have shaped : Extends parent (NativeGoldSingleZeroWire.bindShape parent shape) :=
    NativeTranscriptExtension.absorb parent 1 (NativeTranscript.utf8 "packed zerocheck v1") _
      ⟨by change (NativeTranscript.utf8 "packed zerocheck v1").length < _; decide +kernel,fits⟩
  change Extends parent (NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count).pending
  rw [header.2.1,header.2.2.1]
  exact shaped.trans ((NativePrimeIndexExtension.prime_prepare _ .vector).trans
    (NativeTranscriptExtension.beginField _ NativeGoldPackedZeroVerifier.equalityLabel goldilocksModulus request.count.val (by decide +kernel)))

theorem parent_sources (parent : Transcript) (shape : Shape) (request : Request)
    (header : Header parent shape request)
    (fits : (NativeGoldPackedShape.shapeCodec.encode shape).length < TranscriptFrame.lengthLimit)
    (framed : Framed parent) :
    (NativeParentLedger.direct parent.input).Sublist (NativeParentLedger.direct (fieldPhase request).pending.input) :=
  NativeRootExtensionMentions.direct framed (request_extends parent shape request header fits)

end FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources
