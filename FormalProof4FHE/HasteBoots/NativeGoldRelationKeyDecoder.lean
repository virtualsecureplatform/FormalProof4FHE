module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingTail
public import FormalProof4FHE.HasteBoots.NativeParentLedger
import all Init.Data.String.Defs
@[expose] public section

/-! A decoder for the shape and the ordered source keys of a canonical packed
relation from the bytes of a framed transcript input. It parses the frames,
takes the last kind-one frame with the relation label and reads its payload
(shape, contexts, roots).

Claimed: the decoder returns the shape and the ordered keys bound by
`NativeGoldRelationPreflight.bindSources` on every framed descendant that
appends no further frame with that label (`decode_complete`); every decoded
key is a direct mention of the input (`decode_mentions`); the header of the
single equality request and every later ZeroCheck frame avoid the label
(`request_avoiding`, `named_zero`). Not claimed: any statement about inputs of
another form, or a refinement of the Rust deserializer. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationKeyDecoder
open NativeRootInputView (relationLabel RelationBindingFields relationBindingCodec relationSources)
open NativeGoldRelationPreflight (bindSources payload contexts roots)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroVerifier (Request)
open NativeGoldSingleEqualityHistory (Header)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeCanonicalLookupWire (Source)
open NativePrefixCodec (Vector)
open NativeTranscript (Transcript utf8)
open NativeTranscriptFraming (Framed AvoidingExtension)
open NativeFields (goldilocksModulus)
open TranscriptFrame (Frame)
open InputIndexedOracle (Input)
noncomputable section

/-- A kind-one frame carrying the relation label. -/
def Named (marker : Frame) : Prop := marker.kind = 1 ∧ marker.label = relationLabel

/-- The last kind-one frame carrying the relation label. -/
def lastRelation : List Frame → Option Frame
  | [] => none
  | frame :: tail =>
    (lastRelation tail).orElse (fun _ => if frame.kind = 1 ∧ frame.label = relationLabel then some frame else none)

theorem lastRelation_absent (suffix : List Frame) (absent : ∀ frame ∈ suffix, ¬Named frame) :
    lastRelation suffix = none := by
  induction suffix with
  | nil => rfl
  | cons head tail ih =>
    rw [lastRelation,ih (fun frame member => absent frame (List.mem_cons_of_mem head member))]
    exact ite_eq_right (absent head List.mem_cons_self)

theorem lastRelation_prefix (before suffix : List Frame) {frame : Frame} (found : lastRelation suffix = some frame) :
    lastRelation (before ++ suffix) = some frame := by
  induction before with
  | nil => exact found
  | cons head tail ih =>
    rw [List.cons_append,lastRelation,ih]
    rfl

theorem lastRelation_member (frames : List Frame) {frame : Frame} (found : lastRelation frames = some frame) :
    frame ∈ frames ∧ Named frame := by
  induction frames with
  | nil => cases found
  | cons head tail ih =>
    rw [lastRelation] at found
    cases later : lastRelation tail with
    | some other =>
      rw [later] at found
      cases Option.some.inj found
      exact ⟨List.mem_cons_of_mem head (ih later).1,(ih later).2⟩
    | none =>
      rw [later] at found
      change (if head.kind = 1 ∧ head.label = relationLabel then some head else none) = some frame at found
      split at found
      · rename_i named
        cases Option.some.inj found
        exact ⟨List.mem_cons_self,named⟩
      · cases found

/-- Decode the shape, contexts and roots of the last relation binding of a
framed stream input. -/
def decode (input : Input) : Option RelationBindingFields :=
  ((TranscriptFrame.decodeAll input).bind lastRelation).bind (fun frame =>
    NativeExactCodec.read relationBindingCodec frame.message)

private theorem encodeMany_append (first later : List Frame) :
    TranscriptFrame.encodeMany (first++later) = TranscriptFrame.encodeMany first ++ TranscriptFrame.encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,TranscriptFrame.encodeMany,ih,List.append_assoc]

/-- A relation frame appended to a framed parent is the last labelled frame of
every descendant whose later frames avoid the label. -/
theorem latest (parent bound after : Transcript) (framed : Framed parent) (message : Input)
    (appended : bound.input = parent.input ++ TranscriptFrame.encode ⟨1,relationLabel,message⟩)
    (valid : TranscriptFrame.Valid ⟨1,relationLabel,message⟩)
    (avoid : ∀ marker, Named marker → AvoidingExtension marker bound after) :
    (TranscriptFrame.decodeAll after.input).bind lastRelation = some ⟨1,relationLabel,message⟩ := by
  obtain ⟨before,bytes,beforeValid⟩ := framed
  obtain ⟨suffix,suffixValid,afterBytes,_,_⟩ := avoid ⟨1,relationLabel,message⟩ ⟨rfl,rfl⟩
  have absent : ∀ frame ∈ suffix, ¬Named frame := by
    intro frame member named
    obtain ⟨other,otherValid,otherBytes,_,missing⟩ := avoid frame named
    have encoded := List.append_cancel_left (afterBytes.symm.trans otherBytes)
    have same := TranscriptFrame.encodeMany_injective suffix other suffixValid otherValid encoded
    exact missing (same ▸ member)
  have all : after.input = TranscriptFrame.encodeMany (before ++ ⟨1,relationLabel,message⟩ :: suffix) := by
    rw [afterBytes,appended,bytes,encodeMany_append]
    simp only [TranscriptFrame.encodeMany,List.append_assoc]
  have allValid : ∀ frame ∈ before ++ ⟨1,relationLabel,message⟩ :: suffix, TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | later
    · exact beforeValid frame old
    · rcases List.mem_cons.mp later with rfl | rest
      · exact valid
      · exact suffixValid frame rest
  have found : lastRelation (⟨1,relationLabel,message⟩ :: suffix) = some ⟨1,relationLabel,message⟩ := by
    rw [lastRelation,lastRelation_absent suffix absent]
    rfl
  rw [all,TranscriptFrame.decodeAll_encodeMany _ allValid,Option.bind_some]
  exact lastRelation_prefix before _ found

/-- The decoder returns the bound shape and keys on such a descendant. -/
theorem decode_complete (parent after : Transcript) (framed : Framed parent) (shape : Shape) (keys : Vector Source)
    (valid : TranscriptFrame.Valid ⟨1,relationLabel,payload shape keys⟩)
    (avoid : ∀ marker, Named marker → AvoidingExtension marker (bindSources parent shape keys) after) :
    decode after.input = some (shape,contexts keys,roots keys) := by
  unfold decode
  rw [latest parent (bindSources parent shape keys) after framed (payload shape keys) rfl valid avoid,Option.bind_some]
  exact NativeExactCodec.read_encode relationBindingCodec (shape,contexts keys,roots keys)

/-- The decoded contexts and roots pair up to the ordered keys. -/
theorem sources_keys (shape : Shape) (keys : Vector Source) :
    relationSources (shape,contexts keys,roots keys) = keys.val := by
  change (keys.val.map Prod.fst).zip (keys.val.map Prod.snd) = keys.val
  induction keys.val with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons,List.zip_cons_cons,ih]

theorem decode_nonempty (input : Input) (fields : RelationBindingFields) (decoded : decode input = some fields) :
    input ≠ [] := by
  rintro rfl
  unfold decode at decoded
  rw [TranscriptFrame.decodeAll,ite_eq_left rfl] at decoded
  cases decoded

private theorem mentions_member (frames : List Frame) (frame : Frame) (member : frame ∈ frames) (sources : List Source)
    (recognized : NativeRootInputView.frameSources frame = some sources) :
    sources ⊆ NativeRootInputView.mentions frames := by
  induction frames with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact (NativeRootInputView.head_sources frame tail sources recognized).subset
    · intro key inside
      unfold NativeRootInputView.mentions
      exact List.mem_append_right _ (ih later inside)

/-- Every decoded key is a direct mention of the input. -/
theorem decode_mentions (input : Input) (fields : RelationBindingFields) (decoded : decode input = some fields) :
    relationSources fields ⊆ NativeParentLedger.direct input := by
  unfold decode at decoded
  obtain ⟨frame,selected,parsed⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨frames,all,last⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨member,kind,label⟩ := lastRelation_member frames last
  have message := NativeExactCodec.read_sound relationBindingCodec frame.message fields parsed
  have shaped : frame = ⟨1,relationLabel,relationBindingCodec.encode fields⟩ := by
    obtain ⟨frameKind,frameLabel,frameMessage⟩ := frame
    cases kind
    cases label
    cases message
    rfl
  have recognized := NativeRootInputView.relationBinding_complete fields
  rw [← shaped] at recognized
  simp only [NativeParentLedger.direct,NativeRootInputView.raw,all,Option.map_some,Option.getD_some]
  exact mentions_member frames frame member _ recognized

theorem named_zero {marker : Frame} (named : Named marker) : NativeGoldSingleZeroMarkerExtension.Marker marker := by
  refine ⟨named.1,?_⟩
  intro other member
  rw [named.2]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The header of the single equality request avoids the relation label. -/
theorem request_avoiding (parent : Transcript) (shape : Shape) (request : Request) (header : Header parent shape request)
    (small : NativeGoldSingleZeroFrameBounds.Small shape) (marker : Frame) (named : Named marker) :
    AvoidingExtension marker parent (fieldPhase request).pending := by
  have shaped := NativeGoldSingleZeroFrameBounds.bind_shape_avoiding parent shape small marker (by rw [named.2]; decide +kernel)
  change AvoidingExtension marker parent (NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count).pending
  rw [header.2.1,header.2.2.1]
  have typed : AvoidingExtension marker (NativeGoldSingleZeroWire.bindShape parent shape)
      (TypedFieldRequest.prepare (NativeGoldSingleZeroWire.bindShape parent shape) .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun equal => absurd (named.2.symm.trans (congrArg (·.label) equal)) (by decide +kernel))
  have prime : AvoidingExtension marker (TypedFieldRequest.prepare (NativeGoldSingleZeroWire.bindShape parent shape) .vector)
      (NativePrimeRequest.prepare (NativeGoldSingleZeroWire.bindShape parent shape) .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun equal => absurd (named.2.symm.trans (congrArg (·.label) equal)) (by decide +kernel))
  exact shaped.trans (typed.trans (prime.trans
    (AvoidingExtension.beginField marker _ NativeGoldPackedZeroVerifier.equalityLabel goldilocksModulus request.count.val
      (by decide +kernel) (by rw [named.1]; decide))))

private theorem digests_length (values : Vector NativeRootMessage.Digest) :
    (NativeGoldRelationPreflight.digestVector.encode values).length ≤ 9+64*values.val.length := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeByteCodec.digest.encode values.val 64 (by
    intro value _
    change (List.ofFn value).length ≤ 64
    simp)
  have header := NativeUsizeMessage.encode_length (⟨values.val.length,values.property⟩ : NativeUsizeMessage.Usize)
  change (NativeUsizeMessage.encode ⟨values.val.length,values.property⟩ ++ values.val.flatMap NativeByteCodec.digest.encode).length ≤ _
  rw [List.length_append]
  omega

/-- The relation frame of a small shape with at most `2^21` keys is valid. -/
theorem frame_valid (shape : Shape) (keys : Vector Source) (small : NativeGoldSingleZeroFrameBounds.Small shape)
    (count : keys.val.length ≤ 2^21) : TranscriptFrame.Valid ⟨1,relationLabel,payload shape keys⟩ := by
  have contextBytes := digests_length (contexts keys)
  have rootBytes := digests_length (roots keys)
  have contextCount : (contexts keys).val.length = keys.val.length := by simp only [contexts,List.length_map]
  have rootCount : (roots keys).val.length = keys.val.length := by simp only [roots,List.length_map]
  rw [contextCount] at contextBytes
  rw [rootCount] at rootBytes
  have shapeBytes := NativeGoldSingleZeroFrameBounds.shape_size shape small
  have total := Nat.mul_le_mul_left 64 count
  constructor
  · change relationLabel.length < TranscriptFrame.lengthLimit
    decide +kernel
  · apply lt_of_le_of_lt (show _ ≤ 54+(9243+128)*2^21 from ?_)
      (by decide +kernel : 54+(9243+128)*2^21 < TranscriptFrame.lengthLimit)
    change (NativeGoldPackedShape.shapeCodec.encode shape ++
      (NativeGoldRelationPreflight.digestVector.encode (contexts keys) ++
        NativeGoldRelationPreflight.digestVector.encode (roots keys))).length ≤ _
    simp only [List.length_append]
    omega

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationKeyDecoder
