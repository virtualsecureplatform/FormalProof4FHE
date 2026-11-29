module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
public import FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize
public import FormalProof4FHE.HasteBoots.ReceiptSequence
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all Init.Data.String.Defs
@[expose] public section

/-! Checked raw single-ZeroCheck messages fit native frames under loose
numeric bounds later derived from original statement constructors. Tail
domains come only from the actual successful tail gate, after first coins. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds
open NativeGoldPackedShape (Shape Term maxArity roundDegree)
open NativeGoldPackedZeroWire (Instance First Row)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
noncomputable section

def Small (shape : Shape) : Prop :=
  shape.width.val ≤ 4 ∧ shape.terms.val.length ≤ 2^21 ∧ maxArity shape ≤ 1024

private theorem arity_bound (shape : Shape) (budget : ℕ)
    (bounds : ∀ term ∈ shape.terms.val, term.2.val.length ≤ budget) : maxArity shape ≤ budget := by
  have bounded (terms : List Term) (bounds : ∀ term ∈ terms, term.2.val.length ≤ budget) :
      terms.foldr (fun term rest => max term.2.val.length rest) 0 ≤ budget := by
    induction terms with
    | nil => exact Nat.zero_le _
    | cons head tail ih =>
      exact max_le (bounds head List.mem_cons_self) (ih (fun term member => bounds term (List.mem_cons_of_mem head member)))
  exact bounded shape.terms.val bounds

theorem of_bounds (shape : Shape) (width : shape.width.val ≤ 4) (terms : shape.terms.val.length ≤ 2^21)
    (arity : ∀ term ∈ shape.terms.val, term.2.val.length ≤ 1024) : Small shape :=
  ⟨width,terms,arity_bound shape 1024 arity⟩

private theorem shape_length (shape : Shape) (arity : maxArity shape ≤ 1025) :
    (NativeGoldPackedShape.shapeCodec.encode shape).length ≤ 36+9243*shape.terms.val.length := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeGoldPackedShape.termCodec.encode shape.terms.val 9243 (by
    intro term member
    have factors := (NativeGoldPackedShape.arity_le shape term member).trans arity
    have words := CheckedPcsMetadataSize.row_length term.2
    have coefficient := NativeUsizeMessage.encode_length term.1
    change (NativeUsizeMessage.encode term.1 ++ NativeLookupRequestWire.rowCodec.encode term.2).length ≤ _
    rw [List.length_append]
    omega)
  have variablesSize := NativeUsizeMessage.encode_length shape.numVariables
  have widthSize := NativeUsizeMessage.encode_length shape.width
  have factorsSize := NativeUsizeMessage.encode_length shape.numFactors
  have countSize := NativeUsizeMessage.encode_length (⟨shape.terms.val.length,shape.terms.property⟩ : NativeUsizeMessage.Usize)
  rw [NativeGoldPackedShape.shape_encode]
  change (NativeUsizeMessage.encode shape.numVariables ++ (NativeUsizeMessage.encode shape.width ++
    (NativeUsizeMessage.encode shape.numFactors ++ (NativeUsizeMessage.encode ⟨shape.terms.val.length,shape.terms.property⟩ ++
      shape.terms.val.flatMap NativeGoldPackedShape.termCodec.encode)))).length ≤ _
  simp only [List.length_append]
  omega

theorem shape_fits (shape : Shape) (terms : shape.terms.val.length ≤ 2^21) (arity : maxArity shape ≤ 1025) :
    (NativeGoldPackedShape.shapeCodec.encode shape).length < TranscriptFrame.lengthLimit :=
  lt_of_le_of_lt ((shape_length shape arity).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 9243 terms) 36))
    (by decide +kernel : 36+9243*2^21 < TranscriptFrame.lengthLimit)

theorem shape_size (shape : Shape) (small : Small shape) :
    (NativeGoldPackedShape.shapeCodec.encode shape).length ≤ 36+9243*2^21 :=
  (shape_length shape (small.2.2.trans (by decide +kernel : 1024 ≤ 1025))).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 9243 small.2.1) 36)

theorem reduced_bounds (shape reduced : Shape) (small : Small shape)
    (computed : NativeGoldPackedZeroPreflight.reducedShape shape = some reduced) :
    reduced.width.val ≤ 4 ∧ reduced.terms.val.length ≤ 2^21 ∧ maxArity reduced ≤ 1025 := by
  have original := NativeGoldPackedZeroPreflight.reduced_spec shape reduced computed
  have count := congrArg List.length original.2.2.2
  simp only [List.length_map] at count
  refine ⟨by rw [original.2.1]; exact small.1,by rw [count]; exact small.2.1,arity_bound reduced 1025 ?_⟩
  intro term member
  have mapped : (term.1,term.2.val) ∈ reduced.terms.val.map (fun value => (value.1,value.2.val)) := List.mem_map.mpr ⟨term,member,rfl⟩
  rw [original.2.2.2] at mapped
  obtain ⟨old,inside,same⟩ := List.mem_map.mp mapped
  have indices := congrArg Prod.snd same
  have arity := (NativeGoldPackedShape.arity_le shape old inside).trans small.2.2
  have size := congrArg List.length indices
  simp only [List.length_append,List.length_singleton] at size
  omega

private theorem degree_bound (shape : Shape) (degree : ℕ)
    (computed : NativeGoldPackedShape.validate shape = some degree)
    (width : shape.width.val ≤ 4) (arity : maxArity shape ≤ 1025) : degree+1 ≤ 7176 := by
  have same := (NativeGoldPackedShape.validate_iff shape degree).mp computed |>.2
  have factor : 2*shape.width.val-1 ≤ 7 := by omega
  have total := Nat.mul_le_mul factor arity
  rw [same]
  change (2*shape.width.val-1)*maxArity shape+1 ≤ _
  omega

theorem row_fits (row : Row) (size : row.val.length ≤ 7176) :
    (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit :=
  lt_of_le_of_lt ((CheckedPcsMetadataSize.row_length row).trans (Nat.mul_le_mul_left 9 (Nat.add_le_add_right size 1)))
    (by decide +kernel : 9*(7176+1) < TranscriptFrame.lengthLimit)

theorem first_fits (shape : Shape) (first : First) (small : Small shape)
    (checked : NativeGoldPackedChecks.checkFirst shape first = true) :
    (NativeGoldPackedZeroWire.firstCodec.encode first).length < TranscriptFrame.lengthLimit := by
  obtain ⟨degree,computed,count,rows⟩ := NativeGoldPackedChecks.first_checked shape first checked
  have degreeSize := degree_bound shape degree computed small.1 (small.2.2.trans (by decide +kernel : 1024 ≤ 1025))
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.rowCodec.encode first.val 64593 (by
    intro row member
    have rowSize := CheckedPcsMetadataSize.row_length row
    rw [(rows row member).1] at rowSize
    omega)
  have total := Nat.mul_le_mul_left 64593 (count.le.trans small.1)
  have header := NativeUsizeMessage.encode_length (⟨first.val.length,first.property⟩ : NativeUsizeMessage.Usize)
  apply lt_of_le_of_lt (show _ ≤ 258381 from ?_) (by decide +kernel : 258381 < TranscriptFrame.lengthLimit)
  change (NativeUsizeMessage.encode ⟨first.val.length,first.property⟩ ++ first.val.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤ _
  rw [List.length_append]
  omega

/-- The typed Goldilocks request header does not advance the receipt ordinal. -/
theorem vector_pending_receipts (parent : Transcript) (label : InputIndexedOracle.Input)
    (count : NativeUsizeMessage.Usize) (framed : ReceiptSequence.Framed parent)
    (labelFits : label.length < TranscriptFrame.lengthLimit) :
    ReceiptFrameView.frames (NativePrimeRequest.phase NativeFields.goldilocksModulus
      parent .vector label count).pending.input = ReceiptFrameView.frames parent.input := by
  have kind := ReceiptSequence.absorb parent 1 (utf8 "typed request kind")
    (TypedFieldRequest.kindBytes .vector) framed
    ⟨by decide, by decide⟩ (by decide)
  have prime := ReceiptSequence.absorb (TypedFieldRequest.prepare parent .vector) 1
    (utf8 "field challenge kind") (utf8 "prime vector") kind.1
    ⟨by decide, by decide⟩ (by decide)
  have pending := ReceiptSequence.begin_field (NativePrimeRequest.prepare parent .vector)
    label NativeFields.goldilocksModulus count.val prime.1 labelFits
  exact pending.2.trans (prime.2.trans kind.2)

theorem bind_shape_receipts (parent : Transcript) (shape : Shape) (small : Small shape)
    (framed : ReceiptSequence.Framed parent) :
    ReceiptFrameView.frames (NativeGoldSingleZeroWire.bindShape parent shape).input =
      ReceiptFrameView.frames parent.input :=
  (ReceiptSequence.absorb parent 1 (utf8 "packed zerocheck v1") _ framed
    ⟨by change (utf8 "packed zerocheck v1").length < TranscriptFrame.lengthLimit; decide,
      shape_fits shape small.2.1 (small.2.2.trans (by decide : 1024 ≤ 1025))⟩ (by decide)).2

theorem bind_first_receipts (parent : Transcript) (shape : Shape) (proof : Instance) (small : Small shape)
    (checked : NativeGoldPackedChecks.checkFirst shape proof.first = true) (framed : ReceiptSequence.Framed parent) :
    ReceiptFrameView.frames (NativeGoldSingleZeroWire.bindFirst parent proof.first).input =
      ReceiptFrameView.frames parent.input :=
  (ReceiptSequence.absorb parent 1 (utf8 "packed zero first message") _ framed
    ⟨by change (utf8 "packed zero first message").length < TranscriptFrame.lengthLimit; decide,
      first_fits shape proof.first small checked⟩ (by decide)).2

theorem bind_round_receipts (parent : Transcript) (row : Row)
    (fits : (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit)
    (framed : ReceiptSequence.Framed parent) :
    ReceiptFrameView.frames (NativeGoldSingleZeroWire.bindRound parent row).input =
      ReceiptFrameView.frames parent.input :=
  (ReceiptSequence.absorb parent 1 (utf8 "packed round") _ framed
    ⟨by change (utf8 "packed round").length < TranscriptFrame.lengthLimit; decide, fits⟩ (by decide)).2

theorem begin_tail_receipts (parent : Transcript) (shape : Shape) (proof : Instance)
    (expected : List NativeFieldRepresentation.GoldWord) (bound : Transcript) (small : Small shape)
    (computed : NativeGoldSingleZeroWire.beginTail parent shape proof expected = some bound)
    (framed : ReceiptSequence.Framed parent) :
    ReceiptFrameView.frames bound.input = ReceiptFrameView.frames parent.input := by
  obtain ⟨reduced, _, fits, built, _, _, _, count, same⟩ :=
    NativeGoldSingleZeroWire.beginTail_spec parent bound shape proof expected computed
  have bounds := reduced_bounds shape reduced small built
  have first := ReceiptSequence.absorb parent 1 (utf8 "packed sumcheck v1")
    (NativeGoldPackedShape.shapeCodec.encode reduced) framed
    ⟨by change (utf8 "packed sumcheck v1").length < TranscriptFrame.lengthLimit; decide,
      shape_fits reduced bounds.2.1 bounds.2.2⟩ (by decide)
  have second := ReceiptSequence.absorb _ 1 (utf8 "packed claimed sum")
    (NativeLookupRequestWire.rowCodec.encode ⟨expected,fits⟩) first.1
    ⟨by change (utf8 "packed claimed sum").length < TranscriptFrame.lengthLimit; decide,
      row_fits ⟨expected,fits⟩ (count.le.trans (bounds.1.trans (by decide : 4 ≤ 7176)))⟩ (by decide)
  rw [same]
  exact second.2.trans first.2

theorem bind_shape (parent : Transcript) (shape : Shape) (small : Small shape) :
    Extends parent (NativeGoldSingleZeroWire.bindShape parent shape) := by
  apply NativeTranscriptExtension.absorb parent 1 (utf8 "packed zerocheck v1") _
  exact ⟨by change (utf8 "packed zerocheck v1").length < TranscriptFrame.lengthLimit; decide +kernel,
    shape_fits shape small.2.1 (small.2.2.trans (by decide +kernel : 1024 ≤ 1025))⟩

theorem bind_first (parent : Transcript) (shape : Shape) (proof : Instance) (small : Small shape)
    (checked : NativeGoldPackedChecks.checkFirst shape proof.first = true) :
    Extends parent (NativeGoldSingleZeroWire.bindFirst parent proof.first) := by
  apply NativeTranscriptExtension.absorb parent 1 (utf8 "packed zero first message") _
  exact ⟨by change (utf8 "packed zero first message").length < TranscriptFrame.lengthLimit; decide +kernel,
    first_fits shape proof.first small checked⟩

open NativeTranscriptFraming (AvoidingExtension)

theorem bind_shape_avoiding (parent : Transcript) (shape : Shape) (small : Small shape)
    (marker : TranscriptFrame.Frame) (safe : marker.label ≠ utf8 "packed zerocheck v1") :
    AvoidingExtension marker parent (NativeGoldSingleZeroWire.bindShape parent shape) :=
  AvoidingExtension.absorb marker parent ⟨1, utf8 "packed zerocheck v1", _⟩
    ⟨by change (utf8 "packed zerocheck v1").length < _; decide +kernel,
      shape_fits shape small.2.1 (small.2.2.trans (by decide +kernel : 1024 ≤ 1025))⟩
    (fun same => safe (congrArg (·.label) same))

theorem bind_first_avoiding (parent : Transcript) (shape : Shape) (proof : Instance) (small : Small shape)
    (checked : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (marker : TranscriptFrame.Frame) (safe : marker.label ≠ utf8 "packed zero first message") :
    AvoidingExtension marker parent (NativeGoldSingleZeroWire.bindFirst parent proof.first) :=
  AvoidingExtension.absorb marker parent ⟨1, utf8 "packed zero first message", _⟩
    ⟨by change (utf8 "packed zero first message").length < _; decide +kernel,
      first_fits shape proof.first small checked⟩
    (fun same => safe (congrArg (·.label) same))

theorem begin_tail (parent : Transcript) (shape : Shape) (proof : Instance) (expected : List NativeFieldRepresentation.GoldWord)
    (bound : Transcript) (small : Small shape)
    (computed : NativeGoldSingleZeroWire.beginTail parent shape proof expected = some bound) :
    Extends parent bound ∧ ∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit := by
  obtain ⟨reduced,degree,fits,built,validated,_,rows,count,same⟩ := NativeGoldSingleZeroWire.beginTail_spec parent bound shape proof expected computed
  have bounds := reduced_bounds shape reduced small built
  have degreeSize := degree_bound reduced degree validated bounds.1 bounds.2.2
  have shapes : Extends parent (NativeTranscript.appendBytes parent (utf8 "packed sumcheck v1") (NativeGoldPackedShape.shapeCodec.encode reduced)) := by
    apply NativeTranscriptExtension.absorb parent 1 (utf8 "packed sumcheck v1") _
    exact ⟨by change (utf8 "packed sumcheck v1").length < TranscriptFrame.lengthLimit; decide +kernel,
      shape_fits reduced bounds.2.1 bounds.2.2⟩
  constructor
  · rw [same]
    apply shapes.trans
    apply NativeTranscriptExtension.absorb _ 1 (utf8 "packed claimed sum") _
    exact ⟨by change (utf8 "packed claimed sum").length < TranscriptFrame.lengthLimit; decide +kernel,
      row_fits ⟨expected,fits⟩ (count.le.trans (bounds.1.trans (by decide +kernel : 4 ≤ 7176)))⟩
  · intro row member
    exact row_fits row ((rows row member).le.trans degreeSize)

theorem begin_tail_avoiding (parent : Transcript) (shape : Shape) (proof : Instance)
    (expected : List NativeFieldRepresentation.GoldWord) (bound : Transcript) (small : Small shape)
    (computed : NativeGoldSingleZeroWire.beginTail parent shape proof expected = some bound)
    (marker : TranscriptFrame.Frame) (shapeLabel : marker.label ≠ utf8 "packed sumcheck v1")
    (sumLabel : marker.label ≠ utf8 "packed claimed sum") :
    AvoidingExtension marker parent bound ∧
      ∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit := by
  obtain ⟨reduced, degree, fits, built, validated, _, rows, count, same⟩ :=
    NativeGoldSingleZeroWire.beginTail_spec parent bound shape proof expected computed
  have bounds := reduced_bounds shape reduced small built
  have degreeSize := degree_bound reduced degree validated bounds.1 bounds.2.2
  constructor
  · rw [same]
    exact (AvoidingExtension.absorb marker parent ⟨1, utf8 "packed sumcheck v1", NativeGoldPackedShape.shapeCodec.encode reduced⟩
      ⟨by change (utf8 "packed sumcheck v1").length < _; decide +kernel, shape_fits reduced bounds.2.1 bounds.2.2⟩
      (fun equal => shapeLabel (congrArg (·.label) equal))).trans
      (AvoidingExtension.absorb marker _ ⟨1, utf8 "packed claimed sum", NativeLookupRequestWire.rowCodec.encode ⟨expected, fits⟩⟩
        ⟨by change (utf8 "packed claimed sum").length < _; decide +kernel,
          row_fits ⟨expected, fits⟩ (count.le.trans (bounds.1.trans (by decide +kernel : 4 ≤ 7176)))⟩
        (fun equal => sumLabel (congrArg (·.label) equal)))
  · intro row member
    exact row_fits row ((rows row member).le.trans degreeSize)

theorem single_packet_member (proof : Instance) (round : NativeUsizeMessage.Usize) (packet : NativeGoldPackedZeroWire.RoundPacket)
    (message : Row)
    (computed : NativeGoldPackedBatchRoundPacket.packet round (NativeGoldSingleZeroVerifier.certificate proof) = some packet)
    (selected : packet.messages.val.head? = some message) : message ∈ proof.rest.val := by
  obtain ⟨messages,collected,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · have same := Option.some.inj rest
    cases same
    have related := NativeGoldPackedBatchRoundPacket.collect_related round.val [proof] messages collected
    cases related with
    | cons found tail =>
      cases tail
      have same := Option.some.inj selected
      subst message
      exact List.mem_of_getElem? found
  · contradiction

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds
