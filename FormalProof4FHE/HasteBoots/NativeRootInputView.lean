module
public import FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire
public import FormalProof4FHE.HasteBoots.NativeGoldPcsBinding
public import FormalProof4FHE.HasteBoots.NativeExactCodec
public import FormalProof4FHE.HasteBoots.NativeGoldBatchMessage
public import FormalProof4FHE.HasteBoots.NativeGoldLinearMessage
public import FormalProof4FHE.HasteBoots.NativeBabyBearKeySwitchBinding
public import FormalProof4FHE.HasteBoots.NativeAccumulatorSourceWire
public import FormalProof4FHE.HasteBoots.NativeGoldPackedShape
import all Init.Data.String.Defs
@[expose] public section

/-! Structural context/root mentions in complete native framed inputs.
Canonical bind, linear relation and registry source vectors retain their original order and
repetitions; single PCS openings pair adjacent context/root frames, and native
batch messages retain their complete context/root tuple.
Mention extraction does not establish trusted-parameter identity, root
availability, helper-parent association or first-exposure registration. -/
namespace FormalProof4FHE.HasteBoots.NativeRootInputView
open InputIndexedOracle (Input)
open NativeCanonicalLookupWire (Binding)

def readBindingAt (expected : ℕ) (input : Input) : Option (Binding × Input) := do
  let (config,rest) ← NativeLookupRequestWire.configCodec.read input
  let (degree,rest) ← NativePrefixCodec.usize.read rest
  if degree.val = expected then
    let (helper,rest) ← NativeByteCodec.digest.read rest
    let (sources,rest) ← NativeCanonicalLookupWire.sourcesCodec.read rest
    pure (⟨config,helper,sources⟩,rest)
  else none

def readBinding (input : Input) : Option (Binding × Input) := readBindingAt 3 input

def bindingPayloadAt (degree : NativeUsizeMessage.Usize) (binding : Binding) : Input :=
  NativeLookupRequestWire.configCodec.encode binding.config ++ NativeUsizeMessage.encode degree ++
    NativeByteCodec.digest.encode binding.helper ++ NativeCanonicalLookupWire.sourcesCodec.encode binding.sources

theorem readBindingAt_payload (degree : NativeUsizeMessage.Usize) (binding : Binding) (suffix : Input) :
    readBindingAt degree.val (bindingPayloadAt degree binding ++ suffix) = some (binding,suffix) := by
  simp only [readBindingAt,bindingPayloadAt,List.append_assoc,Option.bind_eq_bind]
  rw [NativeLookupRequestWire.configCodec.read_encode,Option.bind_some]
  dsimp only
  rw [show NativeUsizeMessage.encode degree = NativePrefixCodec.usize.encode degree from rfl]
  rw [NativePrefixCodec.usize.read_encode degree
    (NativeByteCodec.digest.encode binding.helper ++ (NativeCanonicalLookupWire.sourcesCodec.encode binding.sources ++ suffix)),Option.bind_some]
  dsimp only
  simp only [ite_true]
  rw [NativeByteCodec.digest.read_encode,Option.bind_some]
  dsimp only
  rw [NativeCanonicalLookupWire.sourcesCodec.read_encode,Option.bind_some]
  rfl

theorem readBinding_payload (binding : Binding) (suffix : Input) :
    readBinding (NativeCanonicalLookupWire.payload binding ++ suffix) = some (binding,suffix) :=
  readBindingAt_payload ⟨3, by decide⟩ binding suffix

def bindingCodec : NativePrefixCodec.Codec Binding where
  encode := NativeCanonicalLookupWire.payload
  read := readBinding
  read_encode := readBinding_payload

def bindingCodecAt (degree : NativeUsizeMessage.Usize) : NativePrefixCodec.Codec Binding where
  encode := bindingPayloadAt degree
  read := readBindingAt degree.val
  read_encode := readBindingAt_payload degree

def babyBindingCodec : NativePrefixCodec.Codec Binding := bindingCodecAt ⟨6, by decide⟩

def knownInputLabel : Input := NativeTranscript.utf8 "canonical key-switch known input v1"

def knownInputSource (message : Input) : Option (List NativeCanonicalLookupWire.Source) :=
  ((NativePrefixCodec.product NativeByteCodec.digest NativeByteCodec.digest).read message).map
    (fun decoded => [decoded.1])

theorem knownInputSource_complete (context root : NativeRootMessage.Digest) (suffix : Input) :
    knownInputSource (List.ofFn context ++ (List.ofFn root ++ suffix)) = some [(context, root)] := by
  change ((NativePrefixCodec.product NativeByteCodec.digest NativeByteCodec.digest).read
    ((NativePrefixCodec.product NativeByteCodec.digest NativeByteCodec.digest).encode (context, root) ++ suffix)).map
      (fun decoded => [decoded.1]) = _
  rw [NativePrefixCodec.Codec.read_encode]
  rfl

theorem knownInputSource_size (message : Input) (sources : List NativeCanonicalLookupWire.Source)
    (parsed : knownInputSource message = some sources) : sources.length ≤ message.length := by
  unfold knownInputSource at parsed
  obtain ⟨decoded, found, rfl⟩ := Option.map_eq_some_iff.mp parsed
  simp only [NativePrefixCodec.product, NativeByteCodec.digest, NativeByteCodec.fixed] at found
  split at found
  · rename_i enough
    rw [List.length_take] at enough
    simp only [List.length_singleton]
    omega
  · contradiction

def nttLabel : Input := NativeTranscript.utf8 "packed tensor NTT v2"

abbrev NttBindingFields :=
  NativePrefixCodec.Vector InputIndexedOracle.Byte ×
    NativeUsizeMessage.Usize × NativeUsizeMessage.Usize × NativeUsizeMessage.Usize ×
    NativeUsizeMessage.Usize × NativeRootMessage.Digest × NativeRootMessage.Digest ×
    NativeRootMessage.Digest × NativeRootMessage.Digest

def nttBindingCodec : NativePrefixCodec.Codec NttBindingFields :=
  let pair := @NativePrefixCodec.product
  let u := NativePrefixCodec.usize
  let d := NativeByteCodec.digest
  pair NativeByteCodec.bytes (pair u (pair u (pair u (pair u (pair d (pair d (pair d d)))))))

def nttSourcePair (fields : NttBindingFields) (side : Bool) : NativeCanonicalLookupWire.Source :=
  let (_, _, _, _, _, coefficientContext, evaluationContext, coefficientRoot, evaluationRoot) := fields
  if side then (evaluationContext, evaluationRoot) else (coefficientContext, coefficientRoot)

def nttBindingSources (fields : NttBindingFields) : List NativeCanonicalLookupWire.Source :=
  [nttSourcePair fields false, nttSourcePair fields true]

def relationLabel : Input := NativeTranscript.utf8 "HasteBoots canonical packed relation v2"

abbrev RelationBindingFields := NativeGoldPackedShape.Shape ×
  NativePrefixCodec.Vector NativeRootMessage.Digest × NativePrefixCodec.Vector NativeRootMessage.Digest

def relationBindingCodec : NativePrefixCodec.Codec RelationBindingFields :=
  NativePrefixCodec.product NativeGoldPackedShape.shapeCodec
    (NativePrefixCodec.product (NativePrefixCodec.vector NativeByteCodec.digest)
      (NativePrefixCodec.vector NativeByteCodec.digest))

def relationSources (fields : RelationBindingFields) : List NativeCanonicalLookupWire.Source :=
  fields.2.1.val.zip fields.2.2.val

def frameSources (frame : TranscriptFrame.Frame) : Option (List NativeCanonicalLookupWire.Source) :=
  if frame.kind = 1 then
    if frame.label = NativeCanonicalLookupWire.registryLabel then
      (NativeExactCodec.read NativeCanonicalLookupWire.sourcesCodec frame.message).map (fun sources => sources.val)
    else if frame.label = NativeCanonicalLookupWire.label then
      (NativeExactCodec.read bindingCodec frame.message).map (fun binding => binding.sources.val)
    else if frame.label = NativeTranscript.utf8 "mw batched row-code v1" then
      (NativeExactCodec.read NativeGoldBatchMessage.codec frame.message).map (fun data => [(data.context,data.root)])
    else if frame.label = NativeGoldLinearMessage.label then
      (NativeExactCodec.read NativeGoldLinearMessage.codec frame.message).map (fun data => data.1.val)
    else if frame.label = knownInputLabel then knownInputSource frame.message
    else if frame.label = NativeBabyBearKeySwitchBinding.label then
      (NativeBabyBearKeySwitchBinding.readBabyBearIncrementSource frame.message).map (fun source => [source])
    else if frame.label = nttLabel then
      (NativeExactCodec.read nttBindingCodec frame.message).map nttBindingSources
    else if frame.label = relationLabel then
      (NativeExactCodec.read relationBindingCodec frame.message).map relationSources
    else if frame.label = NativeBabyBearAccumulatorWire.label then
      (NativeExactCodec.read NativeAccumulatorSourceWire.codec frame.message).map (fun fields => fields.2.2.2.val)
    else none
  else none

theorem relationBinding_complete (fields : RelationBindingFields) :
    frameSources ⟨1, relationLabel, relationBindingCodec.encode fields⟩ = some (relationSources fields) := by
  have registry : relationLabel ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
  have lookup : relationLabel ≠ NativeCanonicalLookupWire.label := by decide +kernel
  have batch : relationLabel ≠ NativeTranscript.utf8 "mw batched row-code v1" := by decide +kernel
  have linear : relationLabel ≠ NativeGoldLinearMessage.label := by decide +kernel
  have known : relationLabel ≠ knownInputLabel := by decide +kernel
  have increment : relationLabel ≠ NativeBabyBearKeySwitchBinding.label := by decide +kernel
  have ntt : relationLabel ≠ nttLabel := by decide +kernel
  simp only [frameSources, ite_true, registry, lookup, batch, linear, known, increment, ntt, ite_false,
    NativeExactCodec.read_encode, Option.map_some]

def relationSourcesFromEnd (distance : ℕ) (input : Input) :
    Option (List NativeCanonicalLookupWire.Source) := do
  let frames ← TranscriptFrame.decodeAll input
  let frame ← frames.reverse[distance]?
  if frame.kind = 1 ∧ frame.label = relationLabel then
    (NativeExactCodec.read relationBindingCodec frame.message).map relationSources
  else none

theorem relationSourcesFromEnd_complete (input : Input) (before after : List TranscriptFrame.Frame)
    (fields : RelationBindingFields)
    (decoded : TranscriptFrame.decodeAll input =
      some (before ++ ⟨1, relationLabel, relationBindingCodec.encode fields⟩ :: after)) :
    relationSourcesFromEnd after.length input = some (relationSources fields) := by
  simp only [relationSourcesFromEnd, decoded, Option.bind_eq_bind, Option.bind_some]
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.getElem?_append_right (by simp),
    List.length_reverse, Nat.sub_self]
  simp only [List.singleton_append, List.getElem?_cons_zero, Option.bind_some, and_self, ite_true,
    NativeExactCodec.read_encode, Option.map_some]

theorem nttBinding_complete (fields : NttBindingFields) :
    frameSources ⟨1, nttLabel, nttBindingCodec.encode fields⟩ = some (nttBindingSources fields) := by
  have registry : nttLabel ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
  have lookup : nttLabel ≠ NativeCanonicalLookupWire.label := by decide +kernel
  have batch : nttLabel ≠ NativeTranscript.utf8 "mw batched row-code v1" := by decide +kernel
  have linear : nttLabel ≠ NativeGoldLinearMessage.label := by decide +kernel
  have known : nttLabel ≠ knownInputLabel := by decide +kernel
  have increment : nttLabel ≠ NativeBabyBearKeySwitchBinding.label := by decide +kernel
  simp only [frameSources, ite_true, registry, lookup, batch, linear, known, increment, ite_false,
    NativeExactCodec.read_encode, Option.map_some]

/-- Read the ordered NTT source pair from a frame at a known distance
from the end of a challenge input. -/
def nttSourcesFromEnd (distance : ℕ) (input : Input) :
    Option (Bool → NativeCanonicalLookupWire.Source) := do
  let frames ← TranscriptFrame.decodeAll input
  let frame ← frames.reverse[distance]?
  if frame.kind = 1 ∧ frame.label = nttLabel then
    let fields ← NativeExactCodec.read nttBindingCodec frame.message
    pure (nttSourcePair fields)
  else none

theorem nttSourcesFromEnd_complete (input : Input) (before after : List TranscriptFrame.Frame)
    (fields : NttBindingFields)
    (decoded : TranscriptFrame.decodeAll input =
      some (before ++ ⟨1, nttLabel, nttBindingCodec.encode fields⟩ :: after)) :
    nttSourcesFromEnd after.length input = some (nttSourcePair fields) := by
  simp only [nttSourcesFromEnd, decoded, Option.bind_eq_bind, Option.bind_some]
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.getElem?_append_right (by simp),
    List.length_reverse, Nat.sub_self]
  simp only [List.singleton_append, List.getElem?_cons_zero, Option.bind_some, and_self, ite_true,
    NativeExactCodec.read_encode]
  rfl

/-- Select the last two NTT bindings in execution order. Other transcript
frames, including sampler receipts, do not affect the selection. -/
def trailingNttSources (input : Input) : Option ((Bool → NativeCanonicalLookupWire.Source) ×
    (Bool → NativeCanonicalLookupWire.Source)) := do
  let frames ← TranscriptFrame.decodeAll input
  let bindings := frames.filter (fun frame => frame.kind == 1 && frame.label == nttLabel)
  match bindings.reverse with
  | last :: first :: _ =>
    let firstFields ← NativeExactCodec.read nttBindingCodec first.message
    let lastFields ← NativeExactCodec.read nttBindingCodec last.message
    pure (nttSourcePair firstFields, nttSourcePair lastFields)
  | _ => none

theorem trailingNttSources_complete (input : Input) (before between after : List TranscriptFrame.Frame)
    (first last : NttBindingFields)
    (decoded : TranscriptFrame.decodeAll input = some (before ++
      ⟨1, nttLabel, nttBindingCodec.encode first⟩ :: (between ++
        ⟨1, nttLabel, nttBindingCodec.encode last⟩ :: after)))
    (betweenClear : ∀ frame ∈ between, frame.kind ≠ 1 ∨ frame.label ≠ nttLabel)
    (afterClear : ∀ frame ∈ after, frame.kind ≠ 1 ∨ frame.label ≠ nttLabel) :
    trailingNttSources input = some (nttSourcePair first, nttSourcePair last) := by
  let keep (frame : TranscriptFrame.Frame) := frame.kind == 1 && frame.label == nttLabel
  have empty (frames : List TranscriptFrame.Frame)
      (clear : ∀ frame ∈ frames, frame.kind ≠ 1 ∨ frame.label ≠ nttLabel) :
      frames.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro frame member
    rcases clear frame member with kind | label
    · simp [keep, kind]
    · simp [keep, label]
  simp only [trailingNttSources, decoded, Option.bind_eq_bind, Option.bind_some, List.filter_append,
    List.filter_cons, beq_self_eq_true, Bool.and_self, ite_true]
  change (match ((before.filter keep) ++ _ :: (between.filter keep ++ _ :: after.filter keep)).reverse with
    | lastFrame :: firstFrame :: _ =>
      (NativeExactCodec.read nttBindingCodec firstFrame.message).bind fun firstFields =>
        (NativeExactCodec.read nttBindingCodec lastFrame.message).bind fun lastFields =>
          some (nttSourcePair firstFields, nttSourcePair lastFields)
    | _ => none) = _
  simp only [empty between betweenClear, empty after afterClear, List.nil_append, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.cons_append, NativeExactCodec.read_encode, Option.bind_some]

theorem babyBearIncrement_complete (binding : NativeBabyBearKeySwitchBinding.Binding)
    (source : NativeCanonicalLookupWire.Source) (degree : binding.degree.val = 6)
    (selected : NativeBabyBearKeySwitchBinding.incrementSource binding 7 = some source) :
    frameSources ⟨1, NativeBabyBearKeySwitchBinding.label,
      NativeBabyBearKeySwitchBinding.codec.encode binding⟩ = some [source] := by
  have registry : NativeBabyBearKeySwitchBinding.label ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
  have lookup : NativeBabyBearKeySwitchBinding.label ≠ NativeCanonicalLookupWire.label := by decide +kernel
  have batch : NativeBabyBearKeySwitchBinding.label ≠ NativeTranscript.utf8 "mw batched row-code v1" := by decide +kernel
  have linear : NativeBabyBearKeySwitchBinding.label ≠ NativeGoldLinearMessage.label := by decide +kernel
  have known : NativeBabyBearKeySwitchBinding.label ≠ knownInputLabel := by decide +kernel
  simp only [frameSources, ite_true, registry, lookup, batch, linear, known, ite_false,
    NativeBabyBearKeySwitchBinding.readBabyBearIncrementSource_encode binding degree, selected,
    Option.map_some]

theorem accumulator_complete (fields : NativeAccumulatorSourceWire.Fields) :
    frameSources ⟨1, NativeBabyBearAccumulatorWire.label, NativeAccumulatorSourceWire.codec.encode fields⟩ = some fields.2.2.2.val := by
  simp only [frameSources,
    show NativeBabyBearAccumulatorWire.label ≠ NativeCanonicalLookupWire.registryLabel by decide +kernel,
    show NativeBabyBearAccumulatorWire.label ≠ NativeCanonicalLookupWire.label by decide +kernel,
    show NativeBabyBearAccumulatorWire.label ≠ NativeTranscript.utf8 "mw batched row-code v1" by decide +kernel,
    show NativeBabyBearAccumulatorWire.label ≠ NativeGoldLinearMessage.label by decide +kernel,
    show NativeBabyBearAccumulatorWire.label ≠ knownInputLabel by decide +kernel,
    show NativeBabyBearAccumulatorWire.label ≠ NativeBabyBearKeySwitchBinding.label by decide +kernel,
    show NativeBabyBearAccumulatorWire.label ≠ nttLabel by decide +kernel,
    show NativeBabyBearAccumulatorWire.label ≠ relationLabel by decide +kernel, ite_false, ite_true,
    NativeExactCodec.read_encode, Option.map_some]

theorem babyBearAccumulator_complete (fields : NativeBabyBearAccumulatorWire.Fields) :
    frameSources (NativeBabyBearAccumulatorWire.frame fields) = some fields.2.2.2.val := by
  have parsed := accumulator_complete (fields.1,NativeAccumulatorSourceWire.widen fields.2.1,
    NativeAccumulatorSourceWire.widen fields.2.2.1,fields.2.2.2)
  rw [NativeAccumulatorSourceWire.baby_encode] at parsed
  exact parsed

theorem registry_complete (sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source) :
    frameSources ⟨1,NativeCanonicalLookupWire.registryLabel,NativeCanonicalLookupWire.sourcesCodec.encode sources⟩ =
      some sources.val := by
  simp only [frameSources,ite_true,NativeExactCodec.read_encode,Option.map_some]

theorem binding_complete (binding : Binding) :
    frameSources ⟨1,NativeCanonicalLookupWire.label,NativeCanonicalLookupWire.payload binding⟩ =
      some binding.sources.val := by
  have labels : NativeCanonicalLookupWire.label ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
  simp only [frameSources,ite_true,labels,ite_false]
  change (NativeExactCodec.read bindingCodec (bindingCodec.encode binding)).map _ = _
  rw [NativeExactCodec.read_encode]
  rfl


theorem batch_complete (data : NativeGoldBatchMessage.Data) :
    frameSources ⟨1,NativeTranscript.utf8 "mw batched row-code v1",NativeGoldBatchMessage.codec.encode data⟩ =
      some [(data.context,data.root)] := by
  have registry : NativeTranscript.utf8 "mw batched row-code v1" ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
  have binding : NativeTranscript.utf8 "mw batched row-code v1" ≠ NativeCanonicalLookupWire.label := by decide +kernel
  simp only [frameSources,ite_true,registry,binding,ite_false,NativeGoldBatchMessage.read_exact,Option.map_some]


theorem knownInput_complete (context root : NativeRootMessage.Digest) (suffix : Input) :
    frameSources ⟨1, knownInputLabel, List.ofFn context ++ (List.ofFn root ++ suffix)⟩ =
      some [(context, root)] := by
  have registry : knownInputLabel ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
  have binding : knownInputLabel ≠ NativeCanonicalLookupWire.label := by decide +kernel
  have batch : knownInputLabel ≠ NativeTranscript.utf8 "mw batched row-code v1" := by decide +kernel
  have linear : knownInputLabel ≠ NativeGoldLinearMessage.label := by decide +kernel
  simp only [frameSources, ite_true, registry, binding, batch, linear, ite_false, knownInputSource_complete]


def single (contextFrame openingFrame : TranscriptFrame.Frame) : Option NativeCanonicalLookupWire.Source :=
  if contextFrame.kind = 1 ∧ contextFrame.label = NativeTranscript.utf8 "mw brakedown row-code v2" ∧
      openingFrame.kind = 1 ∧ openingFrame.label = NativeTranscript.utf8 "mw commitment and query" then do
    let context ← NativeExactCodec.read NativeByteCodec.digest contextFrame.message
    let opening ← NativeExactCodec.read NativeGoldPcsWire.openingCodec openingFrame.message
    pure (context,opening.1)
  else none

theorem single_complete (context root : NativeRootMessage.Digest) (query : NativeGoldPcsWire.Query)
    (values : NativeLookupRequestWire.Row) :
    single ⟨1,NativeTranscript.utf8 "mw brakedown row-code v2",List.ofFn context⟩
      ⟨1,NativeTranscript.utf8 "mw commitment and query",NativeGoldPcsWire.opening root query values⟩ =
      some (context,root) := by
  simp only [single,and_self,ite_true,Option.bind_eq_bind]
  rw [show List.ofFn context = NativeByteCodec.digest.encode context from rfl,
    NativeExactCodec.read_encode,Option.bind_some]
  rw [NativeGoldPcsWire.opening,NativeExactCodec.read_encode,Option.bind_some]
  rfl

def mentions : List TranscriptFrame.Frame → List NativeCanonicalLookupWire.Source
  | [] => []
  | frame :: tail => (frameSources frame).getD [] ++
      (match tail with | [] => [] | next :: _ => (single frame next).toList) ++ mentions tail

def raw (input : Input) : Option (List NativeCanonicalLookupWire.Source) :=
  (TranscriptFrame.decodeAll input).map mentions

theorem raw_complete (frames : List TranscriptFrame.Frame)
    (valid : ∀ frame ∈ frames, TranscriptFrame.Valid frame) :
    raw (TranscriptFrame.encodeMany frames) = some (mentions frames) := by
  rw [raw,TranscriptFrame.decodeAll_encodeMany frames valid]
  rfl

theorem head_sources (frame : TranscriptFrame.Frame) (tail : List TranscriptFrame.Frame)
    (sources : List NativeCanonicalLookupWire.Source) (recognized : frameSources frame = some sources) :
    sources.Sublist (mentions (frame::tail)) := by
  simp only [mentions,recognized,Option.getD_some,List.append_assoc]
  exact List.sublist_append_left _ _

theorem tail_mentions (frame : TranscriptFrame.Frame) (tail : List TranscriptFrame.Frame) :
    (mentions tail).Sublist (mentions (frame::tail)) := by
  simp only [mentions]
  exact List.sublist_append_right _ _

theorem recognized_sources (frames : List TranscriptFrame.Frame) (frame : TranscriptFrame.Frame)
    (member : frame ∈ frames) (sources : List NativeCanonicalLookupWire.Source)
    (recognized : frameSources frame = some sources) : sources.Sublist (mentions frames) := by
  induction frames with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with same | later
    · subst frame
      exact head_sources first rest sources recognized
    · exact (ih later).trans (tail_mentions first rest)


theorem nttBinding_quoted (frames : List TranscriptFrame.Frame) (fields : NttBindingFields)
    (valid : ∀ frame ∈ frames, TranscriptFrame.Valid frame)
    (bound : (⟨1, nttLabel, nttBindingCodec.encode fields⟩ : TranscriptFrame.Frame) ∈ frames) :
    ∃ sources, raw (TranscriptFrame.encodeMany frames) = some sources ∧
      (nttBindingSources fields).Sublist sources :=
  ⟨mentions frames, raw_complete frames valid,
    recognized_sources frames _ bound _ (nttBinding_complete fields)⟩

/-- Appending a prefix does not remove the mentions of an existing suffix. -/
theorem suffix_mentions (before later : List TranscriptFrame.Frame) :
    (mentions later).Sublist (mentions (before++later)) := by
  induction before with
  | nil => exact List.Sublist.refl _
  | cons frame before ih => exact ih.trans (tail_mentions frame (before++later))

/-- A recognized adjacent single-opening pair occurs in the ordered mentions. -/
theorem head_single (contextFrame openingFrame : TranscriptFrame.Frame) (tail : List TranscriptFrame.Frame)
    (source : NativeCanonicalLookupWire.Source) (recognized : single contextFrame openingFrame = some source) :
    source ∈ mentions (contextFrame::openingFrame::tail) := by
  simp [mentions,recognized]

theorem recognized_single (before later : List TranscriptFrame.Frame)
    (contextFrame openingFrame : TranscriptFrame.Frame) (source : NativeCanonicalLookupWire.Source)
    (recognized : single contextFrame openingFrame = some source) :
    source ∈ mentions (before++contextFrame::openingFrame::later) :=
  (suffix_mentions before _).subset (head_single contextFrame openingFrame later source recognized)

/-- A successful raw view uses a complete valid frame decomposition of those exact input bytes. -/
theorem raw_sound (input : Input) (sources : List NativeCanonicalLookupWire.Source) (parsed : raw input = some sources) :
    ∃ frames, (∀ frame ∈ frames, TranscriptFrame.Valid frame) ∧ input = TranscriptFrame.encodeMany frames ∧
      sources = mentions frames := by
  unfold raw at parsed
  cases decoded : TranscriptFrame.decodeAll input with
  | none => simp [decoded] at parsed
  | some frames =>
    simp only [decoded,Option.map_some,Option.some.injEq] at parsed
    obtain ⟨valid,bytes⟩ := TranscriptFrame.decodeAll_sound input frames decoded
    exact ⟨frames,valid,bytes,parsed.symm⟩


private theorem encodeMany_append (first later : List TranscriptFrame.Frame) :
    TranscriptFrame.encodeMany (first++later) =
      TranscriptFrame.encodeMany first ++ TranscriptFrame.encodeMany later := by
  induction first with
  | nil => simp [TranscriptFrame.encodeMany]
  | cons entry rest ih => simp [TranscriptFrame.encodeMany,ih,List.append_assoc]

theorem registry_frames (state : NativeTranscript.Transcript) (frames : List TranscriptFrame.Frame)
    (bytes : state.input = TranscriptFrame.encodeMany frames)
    (sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source) :
    (NativeCanonicalLookupWire.registry state sources).input = TranscriptFrame.encodeMany
      (frames++[⟨1,NativeCanonicalLookupWire.registryLabel,NativeCanonicalLookupWire.sourcesCodec.encode sources⟩]) := by
  rw [NativeCanonicalLookupWire.registry_input,bytes,encodeMany_append]
  simp [TranscriptFrame.encodeMany]

theorem binding_frames (state : NativeTranscript.Transcript) (frames : List TranscriptFrame.Frame)
    (bytes : state.input = TranscriptFrame.encodeMany frames) (binding : Binding) :
    (NativeCanonicalLookupWire.bind state binding).input = TranscriptFrame.encodeMany
      (frames++[⟨1,NativeCanonicalLookupWire.label,NativeCanonicalLookupWire.payload binding⟩]) := by
  rw [NativeCanonicalLookupWire.bind_input,bytes,encodeMany_append]
  simp [TranscriptFrame.encodeMany]

theorem opening_frames (state : NativeTranscript.Transcript) (frames : List TranscriptFrame.Frame)
    (bytes : state.input = TranscriptFrame.encodeMany frames) (context root : NativeRootMessage.Digest)
    (query : NativeGoldPcsWire.Query) (values : NativeLookupRequestWire.Row) :
    (NativeGoldPcsBinding.appendBound state context root query values).input = TranscriptFrame.encodeMany
      (frames++[⟨1,NativeTranscript.utf8 "mw brakedown row-code v2",List.ofFn context⟩,
        ⟨1,NativeTranscript.utf8 "mw commitment and query",NativeGoldPcsWire.opening root query values⟩]) := by
  change (state.input ++ TranscriptFrame.encode ⟨1,NativeTranscript.utf8 "mw brakedown row-code v2",List.ofFn context⟩) ++
    TranscriptFrame.encode ⟨1,NativeTranscript.utf8 "mw commitment and query",NativeGoldPcsWire.opening root query values⟩ = _
  rw [bytes,encodeMany_append]
  simp [TranscriptFrame.encodeMany,List.append_assoc]

theorem raw_registry (state : NativeTranscript.Transcript) (frames : List TranscriptFrame.Frame)
    (bytes : state.input = TranscriptFrame.encodeMany frames)
    (sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (valid : ∀ frame ∈ frames++[⟨1,NativeCanonicalLookupWire.registryLabel,NativeCanonicalLookupWire.sourcesCodec.encode sources⟩],
      TranscriptFrame.Valid frame) :
    ∃ found, raw (NativeCanonicalLookupWire.registry state sources).input = some found ∧ sources.val.Sublist found := by
  rw [registry_frames state frames bytes sources]
  refine ⟨_,raw_complete _ valid,?_⟩
  exact recognized_sources _ _ (by simp) sources.val (registry_complete sources)

theorem raw_binding (state : NativeTranscript.Transcript) (frames : List TranscriptFrame.Frame)
    (bytes : state.input = TranscriptFrame.encodeMany frames) (binding : Binding)
    (valid : ∀ frame ∈ frames++[⟨1,NativeCanonicalLookupWire.label,NativeCanonicalLookupWire.payload binding⟩],
      TranscriptFrame.Valid frame) :
    ∃ found, raw (NativeCanonicalLookupWire.bind state binding).input = some found ∧ binding.sources.val.Sublist found := by
  rw [binding_frames state frames bytes binding]
  refine ⟨_,raw_complete _ valid,?_⟩
  exact recognized_sources _ _ (by simp) binding.sources.val (binding_complete binding)

theorem raw_opening (state : NativeTranscript.Transcript) (frames : List TranscriptFrame.Frame)
    (bytes : state.input = TranscriptFrame.encodeMany frames) (context root : NativeRootMessage.Digest)
    (query : NativeGoldPcsWire.Query) (values : NativeLookupRequestWire.Row)
    (valid : ∀ frame ∈ frames++[⟨1,NativeTranscript.utf8 "mw brakedown row-code v2",List.ofFn context⟩,
        ⟨1,NativeTranscript.utf8 "mw commitment and query",NativeGoldPcsWire.opening root query values⟩],
      TranscriptFrame.Valid frame) :
    ∃ found, raw (NativeGoldPcsBinding.appendBound state context root query values).input = some found ∧
      (context,root) ∈ found := by
  rw [opening_frames state frames bytes context root query values]
  refine ⟨_,raw_complete _ valid,?_⟩
  exact recognized_single frames [] _ _ _ (single_complete context root query values)

end FormalProof4FHE.HasteBoots.NativeRootInputView
