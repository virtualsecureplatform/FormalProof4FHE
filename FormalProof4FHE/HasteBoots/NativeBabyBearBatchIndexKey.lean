module

public import FormalProof4FHE.HasteBoots.NativeBabyBearBatchRoot
public import FormalProof4FHE.HasteBoots.NativeExactCodec
public import FormalProof4FHE.HasteBoots.NativeBabyBearSingleIndexCut
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearBatchIndexKey

open MeasureTheory ProbabilityTheory
open InputIndexedOracle (Input World law)
open OracleProgram (Program run)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeUsizeMessage (Usize)
open NativeBabyBearColumnChecks (BatchQueries BatchClaims RawBatchResponses batchQueriesCodec batchClaimsCodec
  batchResponsesCodec interpretBatch prepareGroups)
open NativeBabyBearBatchRoot (frame randomFrames indexSuffix receiptGeometry)
open NativePrefixCodec (Codec product)
open TranscriptFrame (Frame encodeMany)

abbrev Binding := Digest × Digest × BatchQueries × BatchClaims

def bindingCodec : Codec Binding :=
  product NativeByteCodec.digest (product NativeByteCodec.digest (product batchQueriesCodec batchClaimsCodec))

theorem bindingBytes (context root : Digest) (queries : BatchQueries) (claims : BatchClaims) :
    bindingCodec.encode (context, root, queries, claims) = (frame context root queries claims).message := by
  simp only [bindingCodec, product, NativeByteCodec.digest_encode, frame, List.append_assoc]

structure Quote where
  index : NativeIndexInputView.View
  before : List Frame
  binding : Binding
  samples : Usize
  raw : RawBatchResponses
  receipt : Input

def Quote.fieldFrames (quote : Quote) : List Frame :=
  let (context, root, queries, claims) := quote.binding
  quote.before ++ frame context root queries claims :: randomFrames (receiptGeometry quote.samples)

def Quote.indexParentFrames (quote : Quote) : List Frame :=
  quote.fieldFrames ++
    (indexSuffix quote.receipt quote.raw quote.index.domain quote.index.count).take 2

def readParts (index : NativeIndexInputView.View) : List Frame → Option Quote
  | response :: receipt :: field :: _prime :: _typed :: binding :: rest => do
    let data ← NativeExactCodec.read bindingCodec binding.message
    let raw ← NativeExactCodec.read batchResponsesCodec response.message
    let samples ← NativeIndexInputView.readU64 (field.message.drop 16)
    let quote : Quote := ⟨index, rest.reverse, data, samples, raw, receipt.message⟩
    if index.label = NativeGoldPcsColumns.label ∧ index.before = quote.indexParentFrames then
      some quote
    else none
  | _ => none

def parse (input : Input) : Option Quote :=
  (NativeIndexInputView.parse input).bind fun index => readParts index index.before.reverse

def Quote.groups (quote : Quote) (width numVars left : ℕ) :
    Option (List ℕ × List (List NativeFieldRepresentation.BabyWord × List NativeFieldRepresentation.BabyWord)) := do
  let checked ← interpretBatch width numVars quote.binding.2.2.1 quote.binding.2.2.2
  prepareGroups left checked (quote.raw.2.val.map Subtype.val)

theorem Quote.groups_native (quote : Quote) (width numVars left : ℕ)
    (checked : List (List (NativeBabyBearColumnChecks.QueryPair width)))
    (interpreted : interpretBatch width numVars quote.binding.2.2.1 quote.binding.2.2.2 = some checked) :
    quote.groups width numVars left = prepareGroups left checked (quote.raw.2.val.map Subtype.val) := by
  simp only [Quote.groups, interpreted, Option.bind_eq_bind, Option.bind_some]

theorem readParts_sound {index : NativeIndexInputView.View} {frames : List Frame} {quote : Quote}
    (parsed : readParts index frames = some quote) :
    quote.index = index ∧ index.label = NativeGoldPcsColumns.label ∧ index.before = quote.indexParentFrames := by
  unfold readParts at parsed
  split at parsed
  · obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    dsimp only at parsed
    split at parsed
    · rename_i checked
      cases Option.some.inj parsed
      exact ⟨rfl, checked.1, checked.2⟩
    · contradiction
  · contradiction

theorem parse_sound {input : Input} {quote : Quote} (parsed : parse input = some quote) (profile : Digest) :
    NativePrequeryIndexLaw.requestInput (quote.index.request profile).transcript NativeGoldPcsColumns.label
        quote.index.domain quote.index.count = input ∧
      NativeIndexRequest.check quote.index.domain quote.index.count = true ∧
      quote.index.before = quote.indexParentFrames := by
  obtain ⟨index, indexParsed, read⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨same, label, parent⟩ := readParts_sound read
  have exactIndex := NativeIndexInputView.parse_sound input index indexParsed profile
  rw [same]
  exact ⟨by rw [← label]; exact exactIndex.1, exactIndex.2, parent⟩

/-- The exact native batch key decodes its original queries, claims, and
raw response rows. No query-prefix assignment is read from the proof. -/
theorem parse_native (g : NativeBrakedownParameters.Geometry) (before : List Frame)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (receipt : Input) (raw : RawBatchResponses) (domain count : Usize)
    (valid : NativeIndexRequest.check domain count = true)
    (framed : ∀ entry ∈ (before ++ frame context root queries claims :: randomFrames g) ++
      indexSuffix receipt raw domain count, TranscriptFrame.Valid entry) :
    let parentFrames := (before ++ frame context root queries claims :: randomFrames g) ++
      (indexSuffix receipt raw domain count).take 2
    let index : NativeIndexInputView.View := ⟨parentFrames, NativeGoldPcsColumns.label, domain, count⟩
    parse (encodeMany ((before ++ frame context root queries claims :: randomFrames g) ++
      indexSuffix receipt raw domain count)) =
      some ⟨index, before, (context, root, queries, claims), g.randomCount, raw, receipt⟩ := by
  intro parentFrames index
  let allFrames := (before ++ frame context root queries claims :: randomFrames g) ++ indexSuffix receipt raw domain count
  have exactFrames : index.frames = allFrames := by
    simp only [NativeIndexInputView.View.frames, index, parentFrames, allFrames, indexSuffix, List.take_succ_cons,
      List.take_zero, List.append_assoc, List.cons_append, List.nil_append]
  have parsedIndex : NativeIndexInputView.parse (encodeMany allFrames) = some index := by
    rw [← exactFrames]
    unfold NativeIndexInputView.parse
    rw [TranscriptFrame.decodeAll_encodeMany _ (by rw [exactFrames]; exact framed), Option.bind_some]
    exact NativeIndexInputView.readFrames_native parentFrames NativeGoldPcsColumns.label domain count valid
  change (NativeIndexInputView.parse (encodeMany allFrames)).bind _ = _
  rw [parsedIndex, Option.bind_some]
  have bindingRead := NativeExactCodec.read_encode bindingCodec (context, root, queries, claims)
  rw [bindingBytes] at bindingRead
  have samplesRead : NativeIndexInputView.readU64
      ((TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
        TranscriptFrame.littleEndian 8 g.randomCount.val).drop 16) = some g.randomCount := by
    have drop : (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
        TranscriptFrame.littleEndian 8 g.randomCount.val).drop 16 =
        TranscriptFrame.littleEndian 8 g.randomCount.val := by
      simpa only [TranscriptFrame.littleEndian_length] using
        (List.drop_left (l₁ := TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus)
          (l₂ := TranscriptFrame.littleEndian 8 g.randomCount.val))
    rw [drop, NativeIndexInputView.readU64_encode]
  have read : readParts index index.before.reverse =
      some ⟨index, before, (context, root, queries, claims), g.randomCount, raw, receipt⟩ := by
    simp only [index, parentFrames, randomFrames, indexSuffix, List.take_succ_cons, List.take_zero,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      readParts, bindingRead, NativeExactCodec.read_encode, samplesRead, Option.bind_eq_bind,
      Option.bind_some, List.reverse_reverse]
    split
    · rfl
    · rename_i invalid
      exact False.elim (invalid ⟨True.intro, rfl⟩)
  exact read

def select {S A : Type} (step : S → OracleMachine.Command S A)
    (packet : (S ⊕ A) × List NativeTranscript.Observation) : Option Quote :=
  (CausalStreamExposure.firstRead step packet).bind parse

/-- The selected packet at the actual first batch index read replays
the native query, claim and response bytes under the canonical codecs. -/
theorem select_actual {A : Type} (program : OracleProgram.Program A) (world : InputIndexedOracle.World)
    (g : NativeBrakedownParameters.Geometry) (fuel : ℕ)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (parent : NativeTranscript.Transcript) (before : List Frame)
    (encoded : parent.input = encodeMany before)
    (raw : RawBatchResponses) (domain count : Usize) (state : NativeFieldVector.State)
    (next : NativeTranscript.Transcript)
    (finished : (OracleProgram.run (NativeBabyBearColumnChecks.batchRandom g fuel
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)) world).run.1 = .finished state next)
    (first : ProgramFirstStreamRead.First program world (NativePrequeryIndexLaw.requestInput
      (NativeBabyBearColumnChecks.bindBatchResponses next raw) NativeGoldPcsColumns.label domain count))
    (valid : NativeIndexRequest.check domain count = true)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
    let parentFrames := (before ++ frame context root queries claims :: randomFrames g) ++
      (indexSuffix receipt raw domain count).take 2
    let index : NativeIndexInputView.View := ⟨parentFrames, NativeGoldPcsColumns.label, domain, count⟩
    select OracleProgramMachine.step (OracleProgram.runPrefix first.position program world).run =
      some ⟨index, before, (context, root, queries, claims), g.randomCount, raw, receipt⟩ := by
  intro receipt parentFrames index
  unfold select
  rw [first.selected, Option.bind_some, NativeBabyBearBatchRoot.index_spelling_of_finished_random
    g fuel context root queries claims parent before encoded raw domain count world state next finished]
  exact parse_native g before context root queries claims receipt raw domain count valid
    (NativeBabyBearBatchRoot.receiptIndexFrames_valid g context root queries claims before validBefore
      batchFits raw responseFits domain count world state.phase.consumed)

def Quote.fieldKey (quote : Quote) : Input := encodeMany quote.fieldFrames

theorem fieldKey_native (g : NativeBrakedownParameters.Geometry) (before : List Frame)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (parent : NativeTranscript.Transcript) (encoded : parent.input = encodeMany before)
    (index : NativeIndexInputView.View) (raw : RawBatchResponses) (receipt : Input) :
    (Quote.mk index before (context, root, queries, claims) g.randomCount raw receipt).fieldKey =
      (NativeBabyBearBatchRandomLaw.phase g
        (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input := by
  rw [NativeBabyBearBatchRoot.random_input g context root queries claims parent before encoded]
  rfl

theorem parse_field_mentioned {input : Input} {quote : Quote} (parsed : parse input = some quote) :
    (quote.binding.1, quote.binding.2.1) ∈ NativeParentLedger.direct quote.fieldKey := by
  obtain ⟨index, indexParsed, read⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_, _, parent⟩ := readParts_sound read
  obtain ⟨frames, decoded, readIndex⟩ := Option.bind_eq_some_iff.mp indexParsed
  have suffix := NativeIndexInputView.readFrames_sound frames.reverse index readIndex
  have framesEq : frames = index.frames := by
    simpa only [List.reverse_reverse] using congrArg List.reverse suffix.1
  have valid := (TranscriptFrame.decodeAll_sound input frames decoded).1
  rw [framesEq, NativeIndexInputView.View.frames, parent, Quote.indexParentFrames] at valid
  rcases quote with ⟨index, before, ⟨context, root, queries, claims⟩, samples, raw, receipt⟩
  apply NativeBabyBearBatchRoot.mentions context root queries claims before (randomFrames (receiptGeometry samples))
  intro entry member
  exact valid entry (List.mem_append_left _ (List.mem_append_left _ member))

noncomputable def Quote.checkpoint (quote : Quote) (dummy : Digest) (history : List Observation) :
    MerkleTreeExtractor.QueryLog Input Digest := by
  classical
  exact if mentioned : (quote.binding.1, quote.binding.2.1) ∈ NativeParentLedger.direct quote.fieldKey then
    match CausalFirstStreamPrefix.recover quote.fieldKey history with
    | some prior => NativeBabyBearBatchRoot.fieldReadLog dummy quote.binding.1 quote.binding.2.1
        prior quote.fieldKey mentioned
    | none => []
  else []

theorem checkpoint_at_selected {A : Type} (program : OracleProgram.Program A) (world : InputIndexedOracle.World)
    (position : ℕ) (dummy : Digest) (quote : Quote)
    (selected : select OracleProgramMachine.step (OracleProgram.runPrefix position program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2 quote.fieldKey = true)
    (other : InputIndexedOracle.World)
    (same : (OracleProgram.runPrefix position program other).run =
      (OracleProgram.runPrefix position program world).run)
    (height : NativeMerkleShapeFamily.Height) :
    ⟨(quote.binding.1, height), ⟨quote.binding.2.1,
      quote.checkpoint dummy (OracleProgram.runPrefix position program world).run.2⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (OracleProgram.run program other).run.2).2.checkpoints.checkpoints := by
  classical
  obtain ⟨input, firstRead, parsed⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨first, atPosition⟩ := ProgramStreamReadCoverage.first program world position input firstRead
  have mentioned := parse_field_mentioned parsed
  let history := (OracleProgram.runPrefix position program world).run.2
  obtain ⟨prior, recovered⟩ : ∃ prior, CausalFirstStreamPrefix.recover quote.fieldKey history = some prior := by
    cases h : CausalFirstStreamPrefix.recover quote.fieldKey history with
    | none =>
      have absent := (CausalFirstStreamPrefix.recover_none quote.fieldKey history).mp h
      rw [seen] at absent
      contradiction
    | some prior => exact ⟨prior, rfl⟩
  obtain ⟨_, offset, bytes, after, positive, historyEq⟩ :=
    CausalFirstStreamPrefix.recover_sound quote.fieldKey history prior recovered
  have logEq : quote.checkpoint dummy history =
      NativeBabyBearBatchRoot.fieldReadLog dummy quote.binding.1 quote.binding.2.1 prior quote.fieldKey mentioned := by
    unfold Quote.checkpoint
    rw [dite_eq_left mentioned, recovered]
  have recorded := NativeBabyBearBatchRoot.fieldReadLog_recorded dummy quote.binding.1 quote.binding.2.1
    prior quote.fieldKey mentioned offset bytes positive after height
  rw [← historyEq, ← logEq] at recorded
  exact NativeBabyBearSingleIndexCut.checkpoint_retained_at_index program world input first dummy quote.binding.1
    quote.binding.2.1 height _ (by simpa only [atPosition] using recorded) other (by rwa [atPosition])

attribute [local instance] NativeBabyBearSingleIndexCut.instDecidableEqDigest

def sparseEvent {A : Type} (program : Program A) (profile dummy : Digest)
    (history : List Observation) (quote : Quote) (g : NativeBrakedownParameters.Geometry)
    (role : NativeBrakedownCalibration.Role) (numVars left : ℕ)
    (parent : NativeTranscript.Transcript) (other : World) : Prop :=
    let log := quote.checkpoint dummy history
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let weights := fun (state : NativeFieldVector.State) =>
      state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let response := fun (state : NativeFieldVector.State) =>
      (⟨weights state,
        NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width quote.raw.1.val,
        ((quote.groups width numVars left).map Prod.snd |>.getD []).map fun group => (group.1,
          NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width group.2)⟩ :
          NativeBabyBearColumnChecks.Responses)
∃ fuel state next columns draw,
        (run (NativeBabyBearColumnChecks.batchRandom g fuel parent) other).run.1 = .finished state next ∧
        NativeBabyBearColumnChecks.bindBatchResponses next quote.raw = (quote.index.request profile).transcript ∧
        NativeIndexFirstReadLaw.values g.height (NativeBabyBearColumnChecks.bindBatchResponses next quote.raw)
          NativeGoldPcsColumns.label quote.index.domain quote.index.count other = some draw ∧
        ((NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy quote.binding.2.1 log).card ≤
            radius + (blocks - 1) ∨
          (NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy quote.binding.2.1 log).card ≤
            2 ^ g.height - (radius + 1)) ∧
        (run (NativeBabyBearColumnChecks.verifyDraws g width (response state) quote.binding.2.1 draw columns) other).run.2.Sublist
          (run program other).run.2 ∧
        (run (NativeBabyBearColumnChecks.verifyDraws g width (response state) quote.binding.2.1 draw columns) other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2

/-- Conditional sparse-response bound with the batch response groups and
checkpoint fixed by the first index-read packet. -/
theorem conditional_sparse_at_selected {A : Type} (program : Program A) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : Quote)
    (selected : select OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2 quote.fieldKey = true)
    (g : NativeBrakedownParameters.Geometry) (role : NativeBrakedownCalibration.Role)
    (heightEq : g.height = NativeBrakedownCalibration.height .babyBear role)
    (heightFits : g.height < 64) (numVars left : ℕ) (assignment : List ℕ)
    (groups : List (List NativeFieldRepresentation.BabyWord × List NativeFieldRepresentation.BabyWord))
    (decoded : quote.groups (NativeBrakedownCalibration.testWidth .babyBear role) numVars left =
      some (assignment, groups))
    (parent : NativeTranscript.Transcript)
    (fieldEq : (NativeBabyBearBatchRandomLaw.phase g parent).pending.input = quote.fieldKey)
    (power : quote.index.domain.val = 2 ^ g.height) (quota : 544 ≤ quote.index.count.val) :
    let past := fun other => OracleProgram.runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | sparseEvent program profile dummy (past world).run.2 quote g role numVars left parent other} ≤
      1 / (2 : ENNReal)^141 := by
  intro past
  let log := quote.checkpoint dummy (past world).run.2
  obtain ⟨input, read, parsed⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨keyEq, valid, _⟩ := parse_sound parsed profile
  have readKey := read
  rw [← keyEq] at readKey
  obtain ⟨first, atPosition⟩ := ProgramStreamReadCoverage.first program world position _ readKey
  have apart : (NativeBabyBearBatchRandomLaw.phase g parent).pending.input ≠
      NativePrequeryIndexLaw.requestInput (quote.index.request profile).transcript NativeGoldPcsColumns.label
        quote.index.domain quote.index.count := by
    rw [fieldEq]
    intro equal
    have fresh := first.fresh
    rw [atPosition, ← equal, seen] at fresh
    contradiction
  have fixed := fun other (same : (OracleProgram.runPrefix first.position program other).run =
      (OracleProgram.runPrefix first.position program world).run) =>
    checkpoint_at_selected program world position dummy quote selected seen other
      (by simpa only [atPosition] using same) ⟨g.height, heightFits⟩
  have probability := NativeBabyBearSingleIndexCut.conditional_batch_sparse_columns program world g role heightEq
    quote.raw groups parent (quote.index.request profile).transcript dummy quote.binding.1 quote.binding.2.1
    heightFits log quote.index.domain quote.index.count valid power quota apart first fixed
  dsimp only [sparseEvent, past]
  simpa only [atPosition, decoded, Option.map_some, Option.getD_some] using probability

def Quote.parent (quote : Quote) (profile : Digest) : NativeTranscript.Transcript :=
  let (context, root, queries, claims) := quote.binding
  NativeBabyBearColumnChecks.bindBatchQueries ⟨encodeMany quote.before, profile⟩ context root queries claims

def selectForRole {S A : Type} (step : S → OracleMachine.Command S A) (role : NativeBrakedownCalibration.Role)
    (packet : (S ⊕ A) × List Observation) : Option Quote := do
  let quote ← select step packet
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  if quote.samples = g.randomCount ∧ quote.index.domain.val = 2 ^ g.height ∧
      544 ≤ quote.index.count.val ∧ CausalStreamExposure.seen packet.2 quote.fieldKey = true then
    some quote
  else none

def sparseEventAt {A : Type} (program : Program A) (profile dummy : Digest)
    (role : NativeBrakedownCalibration.Role) (position : ℕ) (world : World) : Prop :=
  let packet := (OracleProgram.runPrefix position program world).run
  (selectForRole OracleProgramMachine.step role packet).elim False fun quote =>
    let vars := NativeBrakedownCalibration.roleVariables .babyBear role
    let left := NativeBrakedownCalibration.left .babyBear role
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    (quote.groups width vars left).isSome = true ∧
      sparseEvent program profile dummy packet.2 quote (ClosedByteMachineBabyBearFieldWork.roleGeometry role)
        role vars left (quote.parent profile) world

noncomputable def charge {S A : Type} (step : S → OracleMachine.Command S A)
    (role : NativeBrakedownCalibration.Role) (packet : (S ⊕ A) × List Observation) : ENNReal :=
  (selectForRole step role packet).elim 0 fun _ => 1 / (2 : ENNReal)^141

theorem conditional_sparseEventAt {A : Type} (program : Program A) (profile dummy : Digest)
    (role : NativeBrakedownCalibration.Role) (position : ℕ) (world : World) :
    let past := fun other => OracleProgram.runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | sparseEventAt program profile dummy role position other} ≤
      charge OracleProgramMachine.step role (past world).run := by
  intro past
  let packet := (past world).run
  let vars := NativeBrakedownCalibration.roleVariables .babyBear role
  let left := NativeBrakedownCalibration.left .babyBear role
  let width := NativeBrakedownCalibration.testWidth .babyBear role
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world _
    (fun other => (selectForRole OracleProgramMachine.step role packet).elim False fun quote =>
      (quote.groups width vars left).isSome = true ∧
        sparseEvent program profile dummy packet.2 quote g role vars left (quote.parent profile) other)
    (fun other same => by
      unfold sparseEventAt
      change (selectForRole OracleProgramMachine.step role (past other).run).elim False _ ↔ _
      rw [same])]
  cases chosen : selectForRole OracleProgramMachine.step role packet with
  | none => simp [chosen, charge, packet]
  | some quote =>
    obtain ⟨candidate, selected, accepted⟩ := Option.bind_eq_some_iff.mp chosen
    dsimp only at accepted
    split at accepted
    · rename_i gates
      cases Option.some.inj accepted
      obtain ⟨samples, power, quota, seen⟩ := gates
      cases decoded : quote.groups width vars left with
      | none => simp [decoded, charge, packet, chosen]
      | some groups =>
        rcases groups with ⟨assignment, groups⟩
        have fieldEq : (NativeBabyBearBatchRandomLaw.phase g (quote.parent profile)).pending.input =
            quote.fieldKey := by
          rcases quote with ⟨index, before, ⟨context, root, queries, claims⟩, count, raw, receipt⟩
          change count = g.randomCount at samples
          subst count
          exact (fieldKey_native g before context root queries claims ⟨encodeMany before, profile⟩ rfl
            index raw receipt).symm
        have heightFits : g.height < 64 :=
          lt_of_le_of_lt (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role) (by decide)
        have bound := conditional_sparse_at_selected program world position profile dummy quote selected seen
          g role (ClosedByteMachineBabyBearFieldWork.roleGeometry_height role) heightFits vars left
          assignment groups decoded (quote.parent profile) fieldEq power quota
        simpa only [charge, show selectForRole OracleProgramMachine.step role (past world).run =
          some quote from chosen, Option.elim_some, decoded, Option.isSome_some, true_and, packet, past] using bound
    · contradiction

theorem sparse_lifetime_le_charge {A : Type} (program : Program A) (profile dummy : Digest)
    (role : NativeBrakedownCalibration.Role) :
    law {world | ∃ position, sparseEventAt program profile dummy role position world} ≤
      ∫⁻ world, (∑' position, charge OracleProgramMachine.step role
        (OracleProgram.runPrefix position program world).run) ∂law := by
  have union : {world | ∃ position, sparseEventAt program profile dummy role position world} =
      ⋃ position, {world | sparseEventAt program profile dummy role position world} := by
    ext world
    simp
  rw [union]
  calc
    _ ≤ ∑' position, law {world | sparseEventAt program profile dummy role position world} := measure_iUnion_le _
    _ ≤ ∑' position, ∫⁻ world, charge OracleProgramMachine.step role
        (OracleProgram.runPrefix position program world).run ∂law := by
      apply ENNReal.tsum_le_tsum
      intro position
      exact OracleHistoryComposition.event_le_packetCharge (OracleProgram.prefix_replay position program)
        law _ _ (conditional_sparseEventAt program profile dummy role position)
    _ = _ := (lintegral_tsum fun position =>
      (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) _).aemeasurable).symm

/-- A finite cover of distinct batch index keys read by the verifier. -/
def KeyBudget {A : Type} (program : Program A) (world : World) (budget : ℕ) : Prop :=
  ∃ keys : Finset Input, keys.card ≤ budget ∧
    ∀ input quote offset bytes, parse input = some quote → bytes ≠ [] →
      Observation.output input offset bytes ∈ (run program world).run.2 → input ∈ keys

/-- A native batch can read its field stream and its receipt stream, and
at most one distinct key accepted by the batch index decoder. -/
theorem KeyBudget.batch (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List Frame) (encoded : parent.input = encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (world : World) :
    KeyBudget (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world 1 := by
  classical
  obtain ⟨key, scope⟩ := NativeBabyBearSingleIndexCut.batch_index_output_scope
    parameters fuel queries claims raw parent root columns world
  refine ⟨{key}, by simp, ?_⟩
  intro input quote offset bytes parsed _ observed
  rcases scope input offset bytes observed with field | receipt | index
  · obtain ⟨g, field⟩ := field
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let fieldFrames := before ++ frame context root queries claims :: randomFrames g
    let prior := before ++ [frame context root queries claims,
      SingleOpeningFieldInputView.typedFrame, SingleOpeningFieldInputView.primeFrame]
    let last : Frame := ⟨4, NativeTranscript.utf8 "mw batch random linear test",
      TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
        TranscriptFrame.littleEndian 8 g.randomCount.val⟩
    have splitField : fieldFrames = prior ++ [last] := by
      simp [fieldFrames, prior, last, randomFrames, SingleOpeningFieldInputView.typedFrame,
        SingleOpeningFieldInputView.primeFrame, List.append_assoc]
    have allValid := NativeBabyBearBatchRoot.receiptIndexFrames_valid g context root queries claims before
      validBefore (batchFits context) raw responseFits parameters.code.blocks parameters.queries world []
    have fieldValid : ∀ entry ∈ fieldFrames, TranscriptFrame.Valid entry :=
      fun entry member => allValid entry (List.mem_append_left _ member)
    obtain ⟨view, viewParsed, _⟩ := Option.bind_eq_some_iff.mp parsed
    rw [field, NativeBabyBearBatchRoot.random_input g context root queries claims parent before encoded,
      show before ++ frame context root queries claims :: randomFrames g = fieldFrames from rfl,
      splitField] at viewParsed
    rw [splitField] at fieldValid
    rw [NativeIndexInputView.parse_none_of_last_kind prior last fieldValid (by change (4 : Fin 9) ≠ 2; decide)]
      at viewParsed
    contradiction
  · obtain ⟨consumed, rfl⟩ := receipt
    obtain ⟨view, viewParsed, _⟩ := Option.bind_eq_some_iff.mp parsed
    unfold NativeIndexInputView.parse at viewParsed
    rw [show NativeReceiptPrefixView.key consumed = NativeTranscript.utf8 "HasteBoots consumed field bytes v1" ++
      consumed from rfl, NativeTranscript.receipt_decode_rejected] at viewParsed
    contradiction
  · obtain ⟨_, _, _, _, equal, _⟩ := index
    exact Finset.mem_singleton.mpr equal

theorem KeyBudget.pure {A : Type} (value : A) (world : World) (budget : ℕ) :
    KeyBudget (.pure value : Program A) world budget := by
  refine ⟨∅, by simp, ?_⟩
  intro input quote offset bytes parsed positive observed
  change Observation.output input offset bytes ∈ ([] : List Observation) at observed
  exact False.elim (List.not_mem_nil observed)

theorem KeyBudget.bind {A B : Type} (first : Program A) (next : A → Program B) (world : World)
    (headBudget tailBudget : ℕ) (head : KeyBudget first world headBudget)
    (tail : KeyBudget (next (run first world).run.1) world tailBudget) :
    KeyBudget (OracleProgram.bind first next) world (headBudget + tailBudget) := by
  classical
  obtain ⟨firstKeys, firstCount, firstCover⟩ := head
  obtain ⟨lastKeys, lastCount, lastCover⟩ := tail
  refine ⟨firstKeys ∪ lastKeys, (Finset.card_union_le _ _).trans (Nat.add_le_add firstCount lastCount), ?_⟩
  intro input quote offset bytes parsed positive observed
  rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append] at observed
  exact Finset.mem_union.mpr (observed.imp
    (firstCover input quote offset bytes parsed positive) (lastCover input quote offset bytes parsed positive))

theorem parse_single_none (frames : List Frame) (receipt : Input)
    (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize)
    (valid : ∀ entry ∈ frames ++ NativeBabyBearSingleIndexCut.indexSuffix receipt raw domain count,
      TranscriptFrame.Valid entry) :
    parse (encodeMany (frames ++ NativeBabyBearSingleIndexCut.indexSuffix receipt raw domain count)) = none := by
  cases parsed : parse (encodeMany (frames ++ NativeBabyBearSingleIndexCut.indexSuffix receipt raw domain count)) with
  | none => rfl
  | some quote =>
    obtain ⟨index, indexParsed, read⟩ := Option.bind_eq_some_iff.mp parsed
    unfold NativeIndexInputView.parse at indexParsed
    rw [TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some] at indexParsed
    have spelling := (NativeIndexInputView.readFrames_sound _ index indexParsed).1
    have prior := congrArg (List.drop 2) spelling
    have before : index.before.reverse =
        ⟨1, NativeTranscript.utf8 "mw linear responses", NativeBabyBearSingleOpening.responsesCodec.encode raw⟩ ::
        ⟨5, NativeBabyBearSingleFieldInput.label, receipt⟩ :: frames.reverse := by
      simpa [NativeIndexInputView.View.frames, NativeBabyBearSingleIndexCut.indexSuffix, List.reverse_append,
        List.append_assoc] using prior.symm
    obtain ⟨_, _, parent⟩ := readParts_sound read
    rw [parent, Quote.indexParentFrames, List.reverse_append] at before
    have label := congrArg (fun entries : List Frame => entries.head?.map (·.label)) before
    have impossible : NativeTranscript.utf8 "mw batch linear responses" =
        NativeTranscript.utf8 "mw linear responses" := by
      simpa [indexSuffix] using label
    exact False.elim ((by decide +kernel : NativeTranscript.utf8 "mw batch linear responses" ≠
      NativeTranscript.utf8 "mw linear responses") impossible)

open NativeBabyBearColumnChecks (RawQuery) in
open NativeBabyBearSingleOpening (Responses responsesCodec queryBytes bindQuery) in
theorem KeyBudget.single (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (query : RawQuery) (claim : NativeBabyBearColumnAuthentication.Row) (raw : Responses)
    (parent : NativeTranscript.Transcript) (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (world : World) :
    KeyBudget (NativeBabyBearSingleOpening.verifyFromParametersTranscript
      parameters fuel query claim raw parent root columns) world 0 := by
  obtain ⟨_, _, scope⟩ := NativeBabyBearSingleIndexCut.single_index_output_scope
    parameters fuel query claim raw parent root columns framed queryFits world
  refine ⟨∅, by simp, ?_⟩
  intro input quote offset bytes parsed _ present
  have logs := congrArg Prod.snd (NativeBabyBearSingleOpening.verifyFromParametersTranscript_run
    parameters fuel query claim raw parent root columns world)
  change (run (NativeBabyBearSingleOpening.verifyFromParameters parameters fuel query claim raw parent root columns)
    world).run.2 = (run (NativeBabyBearSingleOpening.verifyFromParametersTranscript
      parameters fuel query claim raw parent root columns) world).run.2 at logs
  rw [← logs] at present
  obtain ⟨index, decoded, _⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨g, state, next, finished, equal⟩ := (scope input index offset bytes decoded present).2
  obtain ⟨before, encoded, validBefore⟩ := framed
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  let bound := bindQuery parent context root query claim
  obtain ⟨boundFrames, boundEncoded, valid⟩ := NativeBabyBearSingleIndexCut.receiptFrames_valid
    parent before encoded validBefore context root query claim queryFits raw responseFits
    g.randomCount parameters.code.blocks parameters.queries world state.phase.consumed
  have fieldKey : (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input =
        encodeMany (boundFrames ++ NativeBabyBearSingleIndexCut.randomFrames g.randomCount) := by
    rw [NativeBabyBearSingleIndexCut.random_input, boundEncoded, SingleOpeningExposure.encodeMany_append]
  rw [equal, NativeBabyBearSingleIndexCut.index_spelling g fuel bound _ fieldKey raw _ _ world state next finished,
    parse_single_none _ _ _ _ _ valid] at parsed
  contradiction

open ClosedByteMachine ClosedByteMachineWork in
theorem sparse_lifetime_le_work_add_budget {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile dummy : Digest) (role : NativeBrakedownCalibration.Role) (budget : ℕ)
    (covered : ∀ world,
      KeyBudget (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world budget) :
    law {world | ∃ position, sparseEventAt
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify)
      profile dummy role position world} ≤
      (1 / (2 : ENNReal)^141) * (expectedWork code publicData privateData + budget) := by
  classical
  choose keys card covers using covered
  apply (sparse_lifetime_le_charge _ profile dummy role).trans
  apply NativeBabyBearSingleIndexCut.selected_index_charge_le_work_add_budget code publicData privateData fuel verify
    parse (selectForRole OracleProgramMachine.step role) _ budget keys card covers
  intro packet quote chosen
  obtain ⟨candidate, selected, checked⟩ := Option.bind_eq_some_iff.mp chosen
  dsimp only at checked
  split at checked
  · cases Option.some.inj checked
    exact Option.bind_eq_some_iff.mp selected
  · contradiction

open NativeBabyBearColumnChecks (BatchParameters QueryPair Responses prepareResponses verifyDraws
  verifyBatch verifyFromParameters verifyBoundBatch verifyBatchClaims batchRandom bindBatchQueries bindBatchResponses contextInput)
open NativeBabyBearColumnAuthentication (Column)
open NativeFieldRepresentation (BabyWord)
open NativeTranscript (Transcript)

/-- Retain the exact response log and raw collector used by an accepted
native batch, from the actual call inside the enclosing program. -/
theorem accepted_draw_origin {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (fuel : ℕ) (queries : BatchQueries) (claims : BatchClaims)
    (raw : RawBatchResponses) (parent : Transcript) (root : Digest) (columns : List Column)
    (accepted : (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.1 = true)
    (included : (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.2.Sublist
      (run program world).run.2) :
    ∃ (g : NativeBrakedownParameters.Geometry) (checked : List (List (QueryPair parameters.width.val)))
      (state : NativeFieldVector.State) (next : Transcript) (assignment : List ℕ)
      (groups : List (List BabyWord × List BabyWord)) (responses : Responses)
      (draw : Fin parameters.queries.val → Fin (2 ^ g.height)),
      NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      interpretBatch parameters.width.val parameters.numVariables.val queries claims = some checked ∧
      let context := InputIndexedOracle.sha512 world (contextInput parameters)
      (run (batchRandom g fuel (bindBatchQueries parent context root queries claims)) world).run.1 = .finished state next ∧
      NativeBabyBearColumnChecks.checkBatchClaims parameters.leftVariables.val checked claims raw = true ∧
      prepareGroups parameters.leftVariables.val checked (raw.2.val.map Subtype.val) = some (assignment, groups) ∧
      prepareResponses g.height g.columns parameters.code.messageBlocks.val g.blockWidth parameters.width.val
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
        raw.1.val groups = some responses ∧
      NativeIndexFirstReadLaw.values g.height (bindBatchResponses next raw)
        NativeGoldPcsColumns.label parameters.code.blocks parameters.queries world = some draw ∧
      (run (verifyDraws g parameters.width.val responses root draw columns) world).run.1 = true ∧
      (run (verifyDraws g parameters.width.val responses root draw columns) world).run.2.Sublist (run program world).run.2 ∧
      NativeIndexRequest.check parameters.code.blocks parameters.queries = true ∧
      Nonempty (ProgramFirstStreamRead.First program world
        (NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label
          parameters.code.blocks parameters.queries)) := by
  let context := InputIndexedOracle.sha512 world (contextInput parameters)
  obtain ⟨_, g, built, claimsAccepted, claimsLog⟩ :=
    NativeBabyBearColumnChecks.verifyFromParameters_origin parameters fuel queries claims raw parent root columns world accepted
  obtain ⟨checked, interpreted, boundAccepted, checkedClaims⟩ := NativeBabyBearColumnChecks.verifyBatchClaims_origin
    g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val parameters.leftVariables.val
    fuel queries claims raw parent context root parameters.code.blocks parameters.queries columns world claimsAccepted
  obtain ⟨actual, state, next, decoded, finished, length, batchAccepted⟩ := NativeBabyBearColumnChecks.verifyBoundBatch_origin
    g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val parameters.leftVariables.val
    fuel queries claims raw parent context root parameters.code.blocks parameters.queries columns world boundAccepted
  cases Option.some.inj (interpreted.symm.trans decoded)
  let weights := state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
  let batch := verifyBatch g parameters.code.messageBlocks.val parameters.leftVariables.val checked weights
    raw next parameters.code.blocks parameters.queries root columns
  have batchLog : (run batch world).run.2.Sublist (run program world).run.2 := by
    have visible := included
    rw [claimsLog] at visible
    have claimLog := (List.sublist_cons_self _ _).trans visible
    have needed : ¬ (parameters.leftVariables.val > parameters.numVariables.val ∨
        g.randomCount.val ≠ parameters.width.val * g.rows) := by
      intro bad
      simp only [verifyBoundBatch, ite_eq_left bad, run, CanonicalTranscriptSampler.run_pure,
        Bool.false_eq_true] at boundAccepted
    simp only [verifyBatchClaims, decoded, OracleProgram.run_bind, ObservationReplay.run_bind, run,
      CanonicalTranscriptSampler.run_pure, List.append_nil] at claimLog
    change ((run (verifyBoundBatch g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val
      parameters.leftVariables.val fuel queries claims raw parent context root parameters.code.blocks parameters.queries
      columns) world).run.2).Sublist (run program world).run.2 at claimLog
    simp only [verifyBoundBatch, ite_eq_right needed, decoded, OracleProgram.run_bind, ObservationReplay.run_bind,
      show (run (batchRandom g fuel (bindBatchQueries parent context root queries claims)) world).run.1 =
        .finished state next from finished] at claimLog
    exact (List.sublist_append_right _ _).trans claimLog
  obtain ⟨assignment, groups, responses, draw, prepared, encoded, sampled, verified, observed, valid, _⟩ :=
    NativeBabyBearColumnChecks.verifyBatch_accepted g parameters.code.messageBlocks.val parameters.leftVariables.val
      checked weights raw next parameters.code.blocks parameters.queries root columns world batchAccepted
  have positive := (NativeBrakedownParameters.build_spec NativeGoldBlockCode.description parameters g built).basic.2.2.2
  refine ⟨g, checked, state, next, assignment, groups, responses, draw, built, decoded, finished, checkedClaims, prepared, encoded,
    sampled, verified, observed.trans batchLog, valid, ?_⟩
  exact NativeBabyBearColumnChecks.index_first_read_of_accepted g parameters.code.messageBlocks.val
    parameters.leftVariables.val checked weights raw next parameters.code.blocks parameters.queries root columns
    program world (Nat.pos_of_ne_zero positive) batchAccepted batchLog

/-- Earlier field exposure activates the calibrated selector at the checked
first index read. Its parent is the native post-collector transcript. -/
theorem calibrated_quote_of_call {A : Type} (program : Program A) (world : World)
    (role : NativeBrakedownCalibration.Role) (fuel : ℕ) (context root : Digest)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (before : List Frame) (encoded : parent.input = encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (domain count : Usize) (valid : NativeIndexRequest.check domain count = true) (quota : 544 ≤ count.val)
    (power : domain.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (batchRandom (ClosedByteMachineBabyBearFieldWork.roleGeometry role) fuel
      (bindBatchQueries parent context root queries claims)) world).run.1 = .finished state next)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label domain count))
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (NativeBabyBearBatchRandomLaw.phase (ClosedByteMachineBabyBearFieldWork.roleGeometry role)
        (bindBatchQueries parent context root queries claims)).pending.input = true) :
    ∃ quote : Quote, quote.before = before ∧ quote.binding = (context, root, queries, claims) ∧ quote.raw = raw ∧
      quote.index.domain = domain ∧ quote.index.count = count ∧
      quote.parent parent.profile = bindBatchQueries parent context root queries claims ∧
      (quote.index.request parent.profile).transcript = bindBatchResponses next raw ∧
      selectForRole OracleProgramMachine.step role (OracleProgram.runPrefix first.position program world).run =
        some quote := by
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
  let parentFrames := (before ++ frame context root queries claims :: randomFrames g) ++
    (indexSuffix receipt raw domain count).take 2
  let index : NativeIndexInputView.View := ⟨parentFrames, NativeGoldPcsColumns.label, domain, count⟩
  let quote : Quote := ⟨index, before, (context, root, queries, claims), g.randomCount, raw, receipt⟩
  have selected : select OracleProgramMachine.step (OracleProgram.runPrefix first.position program world).run =
      some quote :=
    select_actual program world g fuel context root queries claims parent before encoded raw domain count state next
      finished first valid validBefore batchFits responseFits
  have key := fieldKey_native g before context root queries claims parent encoded index raw receipt
  have chosen : selectForRole OracleProgramMachine.step role (OracleProgram.runPrefix first.position program world).run =
      some quote := by
    unfold selectForRole
    rw [selected]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have visible : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        quote.fieldKey = true := key.symm ▸ seen
    exact ite_eq_left ⟨rfl, power, quota, visible⟩
  have parentEq : (⟨encodeMany before, parent.profile⟩ : Transcript) = parent := by
    cases parent
    simp_all
  have fieldProfile := (NativePrimeIndexExtension.prime_finished NativeFields.babyBearModulus fuel
    (bindBatchQueries parent context root queries claims) .vector (NativeTranscript.utf8 "mw batch random linear test")
    g.randomCount world (by decide +kernel) state next finished)
  obtain ⟨_, _, _, profile⟩ := fieldProfile
  have indexEq : (quote.index.request parent.profile).transcript = bindBatchResponses next raw := by
    have spelling := NativeBabyBearBatchRoot.index_spelling_of_finished_random g fuel context root queries claims
      parent before encoded raw domain count world state next finished
    have inputEq : (bindBatchResponses next raw).input = encodeMany parentFrames := by
      have splitFrames : (before ++ frame context root queries claims :: randomFrames g) ++
          indexSuffix receipt raw domain count = parentFrames ++ (indexSuffix receipt raw domain count).drop 2 := by
        simp only [parentFrames, List.append_assoc, List.take_append_drop]
      change NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label domain count =
        encodeMany ((before ++ frame context root queries claims :: randomFrames g) ++
          indexSuffix receipt raw domain count) at spelling
      rw [splitFrames, SingleOpeningExposure.encodeMany_append] at spelling
      apply List.append_cancel_right (bs := encodeMany ((indexSuffix receipt raw domain count).drop 2))
      simpa only [NativePrequeryIndexLaw.requestInput, NativeIndexRequest.prepare, NativeTranscript.appendBytes,
        NativeTranscript.absorb, indexSuffix, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc, List.drop_succ_cons, List.drop_zero] using spelling
    change (⟨encodeMany parentFrames, parent.profile⟩ : Transcript) = bindBatchResponses next raw
    cases actual : bindBatchResponses next raw with
    | mk actualInput actualProfile =>
      have profileEq : (bindBatchResponses next raw).profile = parent.profile := profile
      simp only [actual] at inputEq profileEq
      simp [inputEq, profileEq]
  refine ⟨quote, rfl, rfl, rfl, rfl, rfl, ?_, indexEq, chosen⟩
  change bindBatchQueries ⟨encodeMany before, parent.profile⟩ context root queries claims = _
  rw [parentEq]

/-- A real accepted column test with either matching cap enters the event
charged at the selected first read. -/
theorem sparseEventAt_of_call {A : Type} (program : Program A) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : Quote) (role : NativeBrakedownCalibration.Role)
    (selected : selectForRole OracleProgramMachine.step role (OracleProgram.runPrefix position program world).run =
      some quote)
    (g : NativeBrakedownParameters.Geometry) (geometry : g = ClosedByteMachineBabyBearFieldWork.roleGeometry role)
    (fuel : ℕ) (state : NativeFieldVector.State) (next : Transcript)
    (assignment : List ℕ) (groups : List (List BabyWord × List BabyWord))
    (responses : Responses) (columns : List Column) (draw : Fin quote.index.count.val → Fin (2 ^ g.height))
    (decoded : quote.groups (NativeBrakedownCalibration.testWidth .babyBear role)
      (NativeBrakedownCalibration.roleVariables .babyBear role) (NativeBrakedownCalibration.left .babyBear role) =
        some (assignment, groups))
    (finished : (run (batchRandom g fuel (quote.parent profile)) world).run.1 = .finished state next)
    (indexParent : bindBatchResponses next quote.raw = (quote.index.request profile).transcript)
    (encoded : prepareResponses g.height g.columns (NativeBrakedownCalibration.message .babyBear role)
      g.blockWidth (NativeBrakedownCalibration.testWidth .babyBear role)
      (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
      quote.raw.1.val groups = some responses)
    (sampled : NativeIndexFirstReadLaw.values g.height (bindBatchResponses next quote.raw)
      NativeGoldPcsColumns.label quote.index.domain quote.index.count world = some draw)
    (accepted : (run (verifyDraws g (NativeBrakedownCalibration.testWidth .babyBear role) responses
      quote.binding.2.1 draw columns) world).run.1 = true)
    (included : (run (verifyDraws g (NativeBrakedownCalibration.testWidth .babyBear role) responses
      quote.binding.2.1 draw columns) world).run.2.Sublist (run program world).run.2)
    (small : let log := quote.checkpoint dummy (OracleProgram.runPrefix position program world).run.2
      let radius := NativeBrakedownCalibration.radius .babyBear role
      let width := NativeBrakedownCalibration.testWidth .babyBear role
      let matching := (NativeBabyBearColumnChecks.matchingPositions g width responses dummy quote.binding.2.1 log).card
      matching ≤ radius + (NativeBrakedownCalibration.message .babyBear role - 1) ∨
        matching ≤ 2 ^ g.height - (radius + 1))
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    sparseEventAt program profile dummy role position world := by
  subst g
  have responseEq := (NativeBabyBearColumnChecks.prepareResponses_spec _ _ _ _ _ _ _ _ _ encoded).2.2.2.2.2
  unfold sparseEventAt
  simp only [selected, Option.elim_some, decoded, Option.isSome_some, true_and, sparseEvent, Option.map_some,
    Option.getD_some]
  refine ⟨fuel, state, next, columns, draw, finished, indexParent, sampled, ?_⟩
  rw [← responseEq]
  exact ⟨small, included, accepted, safe⟩

/-- A calibrated accepted batch enters the charged lifetime event when
its field stream was seen earlier and its actual response is sparse. -/
theorem accepted_calibrated_batch_event {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root dummy : Digest) (columns : List Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (varsEq : parameters.numVariables.val = NativeBrakedownCalibration.roleVariables .babyBear role)
    (leftEq : parameters.leftVariables.val = NativeBrakedownCalibration.left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = NativeBrakedownCalibration.message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (before : List Frame) (framed : parent.input = encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (frame (InputIndexedOracle.sha512 world (contextInput parameters)) root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.1 = true)
    (included : (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.2.Sublist
      (run program world).run.2)
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let context := InputIndexedOracle.sha512 world (contextInput parameters)
    let bound := bindBatchQueries parent context root queries claims
    ∃ (checked : List (List (QueryPair parameters.width.val))) (assignment : List ℕ)
      (groups : List (List BabyWord × List BabyWord)) (state : NativeFieldVector.State) (next : Transcript) (responses : Responses) (draw : Fin parameters.queries.val → Fin (2 ^ g.height))
      (first : ProgramFirstStreamRead.First program world (NativePrequeryIndexLaw.requestInput
        (bindBatchResponses next raw) NativeGoldPcsColumns.label parameters.code.blocks parameters.queries)),
      NativeIndexRequest.check parameters.code.blocks parameters.queries = true ∧
      interpretBatch parameters.width.val parameters.numVariables.val queries claims = some checked ∧
      NativeBabyBearColumnChecks.checkBatchClaims parameters.leftVariables.val checked claims raw = true ∧
      prepareGroups parameters.leftVariables.val checked (raw.2.val.map Subtype.val) = some (assignment, groups) ∧
      prepareResponses g.height g.columns parameters.code.messageBlocks.val g.blockWidth parameters.width.val
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
        raw.1.val groups = some responses ∧
      (run (batchRandom g fuel bound) world).run.1 = .finished state next ∧
      NativeIndexFirstReadLaw.values g.height (bindBatchResponses next raw) NativeGoldPcsColumns.label
        parameters.code.blocks parameters.queries world = some draw ∧
      (run (verifyDraws g parameters.width.val responses root draw columns) world).run.1 = true ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (NativeBabyBearBatchRandomLaw.phase g bound).pending.input = true →
        ∃ quote, quote.binding = (context, root, queries, claims) ∧ quote.raw = raw ∧
          selectForRole OracleProgramMachine.step role (OracleProgram.runPrefix first.position program world).run =
            some quote ∧ (
          (let log := quote.checkpoint dummy (OracleProgram.runPrefix first.position program world).run.2
           let matching := (NativeBabyBearColumnChecks.matchingPositions g parameters.width.val responses dummy root log).card
           let radius := NativeBrakedownCalibration.radius .babyBear role
           matching ≤ radius + (parameters.code.messageBlocks.val - 1) ∨
             matching ≤ 2 ^ g.height - (radius + 1)) →
           sparseEventAt program parent.profile dummy role first.position world)) := by
  intro g context bound
  obtain ⟨actual, checked, state, next, assignment, groups, responses, draw, actualBuilt, interpreted, finished, checkedClaims,
    grouped, normalized, sampled, verified, observed, valid, ⟨first⟩⟩ :=
    accepted_draw_origin program world parameters fuel queries claims raw parent root columns accepted included
  have geometryEq : actual = g := Option.some.inj (actualBuilt.symm.trans built)
  subst actual
  refine ⟨checked, assignment, groups, state, next, responses, draw, first, valid, interpreted, checkedClaims,
    grouped, normalized, finished, sampled, verified, ?_⟩
  intro seen
  obtain ⟨quote, _, binding, response, domain, count, parentEq, indexEq, selected⟩ :=
    calibrated_quote_of_call program world role fuel context root queries claims raw parent before framed
      validBefore batchFits responseFits parameters.code.blocks parameters.queries valid quota power state next finished first seen
  refine ⟨quote, binding, response, selected, ?_⟩
  intro small
  have decoded : quote.groups (NativeBrakedownCalibration.testWidth .babyBear role)
      (NativeBrakedownCalibration.roleVariables .babyBear role) (NativeBrakedownCalibration.left .babyBear role) =
        some (assignment, groups) := by
    rw [← widthEq, ← varsEq, ← leftEq]
    unfold Quote.groups
    simp only [binding, response, interpreted, Option.bind_eq_bind, Option.bind_some]
    exact grouped
  have rootEq : quote.binding.2.1 = root := by rw [binding]
  have shifted : ∃ indexDraw : Fin quote.index.count.val → Fin (2 ^ g.height),
      NativeIndexFirstReadLaw.values g.height (bindBatchResponses next quote.raw) NativeGoldPcsColumns.label
        quote.index.domain quote.index.count world = some indexDraw ∧
      (run (verifyDraws g parameters.width.val responses root indexDraw columns) world).run.1 = true ∧
      (run (verifyDraws g parameters.width.val responses root indexDraw columns) world).run.2.Sublist
        (run program world).run.2 := by
    rw [count, domain, response]
    exact ⟨draw, sampled, verified, observed⟩
  obtain ⟨indexDraw, actualSampled, actualVerified, actualObserved⟩ := shifted
  apply sparseEventAt_of_call program world first.position parent.profile dummy quote role selected g rfl
    fuel state next assignment groups responses columns indexDraw decoded _ _ _ actualSampled _ _ _ safe
  · rw [parentEq]
    exact finished
  · rw [response, indexEq]
  · simpa only [response, ← widthEq, ← blocksEq] using normalized
  · simpa only [rootEq, ← widthEq] using actualVerified
  · simpa only [rootEq, ← widthEq] using actualObserved
  · simpa only [rootEq, ← widthEq, ← blocksEq] using small

/-- In a safe root history, any recorded snapshot of this commitment
recovers exactly the same BabyBear word as the final cache. -/
theorem snapshotWord_eq_current {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64) (dummy context root : Digest)
    (log : MerkleTreeExtractor.QueryLog Input Digest)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (recorded : ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.checkpoints.checkpoints) :
    let final := (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
      (run program world).run.2).2.hash.log
    NativeBabyBearColumnChecks.snapshotWord g dummy root log =
      NativeBabyBearColumnChecks.snapshotWord g dummy root final := by
  intro final
  funext position row coordinate
  unfold NativeBabyBearColumnChecks.snapshotWord
  have equal := safe.1.2.2.payloads (context, ⟨g.height, heightFits⟩) ⟨root, log⟩ recorded
    (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position)
  exact congrArg (fun payload => payload.elim 0 (fun value =>
    NativeBabyBearColumnChecks.view value.val (row.val * g.blockWidth + coordinate.val))) equal

/-- Safe checkpoint payload agreement preserves the entire matching set,
including the rejection of positions with no available payload. -/
theorem matchingPositions_eq_current {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64)
    (width : ℕ) (responses : Responses) (dummy context root : Digest)
    (log : MerkleTreeExtractor.QueryLog Input Digest)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (recorded : ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.checkpoints.checkpoints) :
    NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log =
      NativeBabyBearColumnChecks.matchingPositions g width responses dummy root
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program world).run.2).2.hash.log := by
  ext position
  simp only [NativeBabyBearColumnChecks.matchingPositions, Finset.mem_filter]
  have equal := safe.1.2.2.payloads (context, ⟨g.height, heightFits⟩) ⟨root, log⟩ recorded
    (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position)
  exact and_congr_right (fun _ => iff_of_eq (congrArg (fun payload =>
    payload.elim false (fun row => NativeBabyBearColumnChecks.check g width position.val responses row.val) = true)
    equal))

theorem selectForRole_exposure {S A : Type} (step : S → OracleMachine.Command S A)
    (role : NativeBrakedownCalibration.Role) (packet : (S ⊕ A) × List Observation) (quote : Quote)
    (selected : selectForRole step role packet = some quote) :
    select step packet = some quote ∧ CausalStreamExposure.seen packet.2 quote.fieldKey = true := by
  obtain ⟨candidate, found, checked⟩ := Option.bind_eq_some_iff.mp selected
  dsimp only at checked
  split at checked
  · rename_i gates
    cases Option.some.inj checked
    exact ⟨found, gates.2.2.2⟩
  · contradiction

/-- At the selected index read, the recovered checkpoint word equals the
word at any recorded reference checkpoint for the same commitment. -/
theorem selected_checkpoint_word_eq {A : Type} (program : Program A) (world : World)
    (position : ℕ) (dummy : Digest) (quote : Quote) (role : NativeBrakedownCalibration.Role)
    (selected : selectForRole OracleProgramMachine.step role (OracleProgram.runPrefix position program world).run =
      some quote)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64)
    (reference : MerkleTreeExtractor.QueryLog Input Digest)
    (recorded : ⟨(quote.binding.1, ⟨g.height, heightFits⟩), ⟨quote.binding.2.1, reference⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.checkpoints.checkpoints)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    let recovered := quote.checkpoint dummy (OracleProgram.runPrefix position program world).run.2
    NativeBabyBearColumnChecks.snapshotWord g dummy quote.binding.2.1 recovered =
      NativeBabyBearColumnChecks.snapshotWord g dummy quote.binding.2.1 reference := by
  intro recovered
  obtain ⟨found, seen⟩ := selectForRole_exposure OracleProgramMachine.step role
    (OracleProgram.runPrefix position program world).run quote selected
  have present := checkpoint_at_selected program world position dummy quote found seen world rfl ⟨g.height, heightFits⟩
  have same := snapshotWord_eq_current program world g heightFits dummy quote.binding.1 quote.binding.2.1
    recovered safe present
  have referenceSame := snapshotWord_eq_current program world g heightFits dummy quote.binding.1 quote.binding.2.1
    reference safe recorded
  exact same.trans referenceSame.symm

/-- Every positive batch index output in this log follows a positive read
of the field key named by the same canonical index input. -/
def FieldBeforeIndex (log : List Observation) : Prop :=
  ∀ position input offset values quote,
    log[position]? = some (.output input offset values) → values ≠ [] →
    parse input = some quote →
    CausalStreamExposure.seen (log.take position) quote.fieldKey = true

theorem FieldBeforeIndex.of_noIndex (log : List Observation)
    (quiet : ∀ input offset values quote, parse input = some quote → values ≠ [] →
      .output input offset values ∉ log) : FieldBeforeIndex log := by
  intro position input offset values quote output positive parsed
  exact False.elim (quiet input offset values quote parsed positive (List.mem_of_getElem? output))

theorem FieldBeforeIndex.append {first later : List Observation}
    (head : FieldBeforeIndex first) (tail : FieldBeforeIndex later) :
    FieldBeforeIndex (first ++ later) := by
  intro position input offset values quote output positive parsed
  by_cases inside : position < first.length
  · rw [List.getElem?_append_left inside] at output
    rw [List.take_append_of_le_length inside.le]
    exact head position input offset values quote output positive parsed
  · have after := Nat.le_of_not_gt inside
    rw [List.getElem?_append_right after] at output
    have seen := tail (position - first.length) input offset values quote output positive parsed
    simp only [List.take_append, List.take_of_length_le after, CausalStreamExposure.seen,
      List.any_append] at ⊢
    rw [show (later.take (position - first.length)).any (CausalStreamExposure.touches quote.fieldKey) = true from seen,
      Bool.or_true]

theorem fieldBeforeIndex_of_zero_budget {A : Type} (program : Program A) (world : World)
    (covered : KeyBudget program world 0) : FieldBeforeIndex (run program world).run.2 := by
  obtain ⟨keys, size, contains⟩ := covered
  have empty : keys = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
  apply FieldBeforeIndex.of_noIndex
  intro input offset values quote parsed positive output
  have member := contains input quote offset values parsed positive output
  rw [empty] at member
  exact Finset.notMem_empty input member

theorem fieldBeforeIndex_bind {A B : Type} (first : Program A) (next : A → Program B) (world : World)
    (head : FieldBeforeIndex (run first world).run.2)
    (tail : FieldBeforeIndex (run (next (run first world).run.1) world).run.2) :
    FieldBeforeIndex (run (OracleProgram.bind first next) world).run.2 := by
  rw [OracleProgram.run_bind, ObservationReplay.run_bind]
  exact head.append tail

/-- If every verifier batch index read follows its field read, an index
first read with an unseen field key was paid for before handoff. -/
theorem early_read_attacker_owned {A B : Type} (attacker : Program A) (verify : A → Program B)
    (world : World) (input : Input) (quote : Quote) (parsed : parse input = some quote)
    (first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world input)
    (unseen : CausalStreamExposure.seen
      (OracleProgram.runPrefix first.position (OracleProgram.bind attacker verify) world).run.2 quote.fieldKey = false)
    (verifierOrdered : FieldBeforeIndex (run (verify (run attacker world).run.1) world).run.2) :
    CausalStreamExposure.seen (run attacker world).run.2 input = true := by
  let before := (run attacker world).run.2
  let later := (run (verify (run attacker world).run.1) world).run.2
  let values := InputIndexedOracle.bytes world input first.offset first.count
  let entry := Observation.output input first.offset values
  have output : (before ++ later)[first.position]? = some entry := by
    simpa only [before, later, OracleProgram.run_bind, ObservationReplay.run_bind] using first.outputAt
  have positive : values ≠ [] := by
    apply List.ne_nil_of_length_pos
    simpa only [values, InputIndexedOracle.bytes_length] using first.positive
  by_cases early : first.position < before.length
  · rw [List.getElem?_append_left early] at output
    apply List.any_eq_true.mpr
    refine ⟨entry, List.mem_of_getElem? output, ?_⟩
    simpa only [entry, CausalStreamExposure.touches, decide_eq_true_eq, true_and,
      values, InputIndexedOracle.bytes_length] using first.positive
  · have late := Nat.le_of_not_gt early
    rw [List.getElem?_append_right late] at output
    have seen := verifierOrdered (first.position - before.length) input first.offset values quote output positive parsed
    rw [first.history, OracleProgram.run_bind, ObservationReplay.run_bind] at unseen
    change CausalStreamExposure.seen ((before ++ later).take first.position) quote.fieldKey = false at unseen
    simp only [List.take_append, List.take_of_length_le late, CausalStreamExposure.seen, List.any_append,
      show (later.take (first.position - before.length)).any (CausalStreamExposure.touches quote.fieldKey) = true from seen,
      Bool.or_true, Bool.true_eq_false] at unseen

/-- An accepted batch's distinct index key follows its own canonical field
read. This statement uses the actual log of the native verifier call. -/
theorem accepted_batch_fieldBeforeIndex (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World)
    (before : List Frame) (encoded : parent.input = encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.1 = true) :
    FieldBeforeIndex (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.2 := by
  let call := verifyFromParameters parameters fuel queries claims raw parent root columns
  let context := InputIndexedOracle.sha512 world (contextInput parameters)
  obtain ⟨g, _, state, next, _, _, _, _, built, _, finished, _, _, _, _, _, _, valid, ⟨first⟩⟩ :=
    accepted_draw_origin call world parameters fuel queries claims raw parent root columns accepted (List.Sublist.refl _)
  obtain ⟨geom, actualBuilt, found, returned, collected, ⟨later, head⟩, _⟩ :=
    NativeBabyBearBatchRoot.firstIndex_of_verifyFromParameters parameters fuel queries claims raw parent root columns
      call world accepted (List.Sublist.refl _)
  have same := Option.some.inj (actualBuilt.symm.trans built)
  subst geom
  obtain ⟨sameState, sameNext⟩ := NativeFieldVector.Status.finished.inj (collected.symm.trans finished)
  subst found
  subst returned
  let fieldKey := (NativeBabyBearBatchRandomLaw.phase g (bindBatchQueries parent context root queries claims)).pending.input
  let indexKey := NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label
    parameters.code.blocks parameters.queries
  let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
  let fieldFrames := before ++ frame context root queries claims :: randomFrames g
  let suffix := indexSuffix receipt raw parameters.code.blocks parameters.queries
  let index : NativeIndexInputView.View := ⟨fieldFrames ++ suffix.take 2, NativeGoldPcsColumns.label,
    parameters.code.blocks, parameters.queries⟩
  let decoded : Quote := ⟨index, before, (context, root, queries, claims), g.randomCount, raw, receipt⟩
  have spelling : indexKey = encodeMany (fieldFrames ++ suffix) :=
    NativeBabyBearBatchRoot.index_spelling_of_finished_random g fuel context root queries claims parent before encoded
      raw parameters.code.blocks parameters.queries world state next finished
  have parsed : parse indexKey = some decoded := by
    rw [spelling]
    exact parse_native g before context root queries claims receipt raw parameters.code.blocks parameters.queries valid
      (NativeBabyBearBatchRoot.receiptIndexFrames_valid g context root queries claims before validBefore
        (batchFits context) raw responseFits parameters.code.blocks parameters.queries world state.phase.consumed)
  have fieldSpelling : fieldKey = encodeMany fieldFrames :=
    NativeBabyBearBatchRoot.random_input g context root queries claims parent before encoded
  have fieldEq : decoded.fieldKey = fieldKey :=
    fieldKey_native g before context root queries claims parent encoded index raw receipt
  have apart : fieldKey ≠ indexKey := by
    rw [fieldSpelling, spelling, SingleOpeningExposure.encodeMany_append fieldFrames suffix]
    intro equal
    have lengths := congrArg List.length equal
    rw [List.length_append] at lengths
    have positive : 0 < (encodeMany suffix).length := by
      simp [suffix, indexSuffix, TranscriptFrame.encodeMany, TranscriptFrame.encode]
    omega
  obtain ⟨keys, size, covered⟩ :=
    KeyBudget.batch parameters fuel queries claims raw parent root columns before encoded validBefore batchFits responseFits world
  have indexCovered : indexKey ∈ keys := by
    apply covered indexKey decoded first.offset (InputIndexedOracle.bytes world indexKey first.offset first.count) parsed
    · apply List.ne_nil_of_length_pos
      simpa only [InputIndexedOracle.bytes_length] using first.positive
    · exact List.mem_of_getElem? first.outputAt
  intro position input offset values quote output positive parsedInput
  have inKeys := covered input quote offset values parsedInput positive (List.mem_of_getElem? output)
  have sameInput : input = indexKey := Finset.card_le_one.mp size input inKeys indexKey indexCovered
  subst input
  have sameQuote := Option.some.inj (parsedInput.symm.trans parsed)
  subst quote
  rw [fieldEq]
  change (run call world).run.2 = .hash _ _ :: .start fieldKey ::
    .output fieldKey 0 (InputIndexedOracle.bytes world fieldKey 0 4) :: later at head
  have afterField : 2 < position := by
    rw [head] at output
    by_contra! early
    have options : position = 0 ∨ position = 1 ∨ position = 2 := by omega
    rcases options with rfl | rfl | rfl
    · simp at output
    · simp at output
    · exact apart (Observation.output.inj (Option.some.inj output)).1
  apply List.any_eq_true.mpr
  let field := Observation.output fieldKey 0 (InputIndexedOracle.bytes world fieldKey 0 4)
  have inPrefix : ((run call world).run.2.take position)[2]? = some field := by
    rw [List.getElem?_take_of_lt afterField, head]
    rfl
  exact ⟨field, List.mem_of_getElem? inPrefix, by
    simp [field, CausalStreamExposure.touches, InputIndexedOracle.bytes_length]⟩

theorem parse_of_finished_batch {g : NativeBrakedownParameters.Geometry}
    (fuel : ℕ) (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (parent : Transcript) (before : List Frame) (encoded : parent.input = encodeMany before)
    (raw : RawBatchResponses) (domain count : Usize) (world : World) (state : NativeFieldVector.State)
    (returned : Transcript)
    (finished : (run (batchRandom g fuel (bindBatchQueries parent context root queries claims)) world).run.1 =
      .finished state returned)
    (valid : NativeIndexRequest.check domain count = true)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    ∃ quote, parse (NativePrequeryIndexLaw.requestInput (bindBatchResponses returned raw)
      NativeGoldPcsColumns.label domain count) = some quote ∧
      quote.fieldKey = (NativeBabyBearBatchRandomLaw.phase g (bindBatchQueries parent context root queries claims)).pending.input := by
  let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
  let index : NativeIndexInputView.View := ⟨(before ++ frame context root queries claims :: randomFrames g) ++
    (indexSuffix receipt raw domain count).take 2, NativeGoldPcsColumns.label, domain, count⟩
  let quote : Quote := ⟨index, before, (context, root, queries, claims), g.randomCount, raw, receipt⟩
  refine ⟨quote, ?_, fieldKey_native g before context root queries claims parent encoded index raw receipt⟩
  rw [NativeBabyBearBatchRoot.index_spelling_of_finished_random g fuel context root queries claims parent before encoded
    raw domain count world state returned finished]
  exact parse_native g before context root queries claims receipt raw domain count valid
    (NativeBabyBearBatchRoot.receiptIndexFrames_valid g context root queries claims before validBefore batchFits raw
      responseFits domain count world state.phase.consumed)

end FormalProof4FHE.HasteBoots.NativeBabyBearBatchIndexKey
