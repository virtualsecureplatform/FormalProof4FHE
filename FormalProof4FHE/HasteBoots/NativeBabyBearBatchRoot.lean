module

public import FormalProof4FHE.HasteBoots.NativeBabyBearBatchRandomLaw
public import FormalProof4FHE.HasteBoots.NativeBabyBearSingleOpening
public import FormalProof4FHE.HasteBoots.NativeGoldBatchExposure
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
public import FormalProof4FHE.HasteBoots.ProgramStreamReadCoverage
public import FormalProof4FHE.HasteBoots.NativeFieldReceipt
public import FormalProof4FHE.HasteBoots.NativeEarlyReceiptPrefixRisk
public import FormalProof4FHE.HasteBoots.NativeEarlyReceiptBound
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearBatchRoot

open NativeBabyBearColumnChecks (RawMatrix RawQuery BatchQueries BatchClaims rawMatrixCodec
  batchQueriesCodec batchClaimsCodec)
open NativeBabyBearColumnAuthentication (Row rowCodec)
open NativePrefixCodec (Codec vector)
open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)

/-- Reinterpret BabyBear Montgomery words as the unsigned wire words
consumed by the field-independent root extractor. -/
def wireRow (row : Row) : NativeLookupRequestWire.Row :=
  ⟨row.val.map NativeFieldWire.babyU64, by simpa only [List.length_map] using row.property⟩

theorem wireRow_encode (row : Row) :
    NativeLookupRequestWire.rowCodec.encode (wireRow row) = rowCodec.encode row := by
  rw [NativeLookupRequestWire.row_encode, NativeBabyBearColumnAuthentication.row_encode]
  rfl

def wireMatrix (matrix : RawMatrix) : NativeGoldPcsWire.Matrix :=
  ⟨matrix.1, wireRow matrix.2⟩

private theorem wireMatrix_encode (matrix : RawMatrix) :
    NativeGoldPcsWire.matrixCodec.encode (wireMatrix matrix) = rawMatrixCodec.encode matrix := by
  rw [NativeGoldPcsWire.matrix_encode]
  change _ ++ NativeLookupRequestWire.rowCodec.encode (wireRow matrix.2) =
    _ ++ rowCodec.encode matrix.2
  rw [wireRow_encode]
  rfl

def wirePair (pair : RawMatrix × RawMatrix) : NativeGoldPcsWire.Pair :=
  (wireMatrix pair.1, wireMatrix pair.2)

private theorem wirePair_encode (pair : RawMatrix × RawMatrix) :
    NativeGoldPcsWire.pairCodec.encode (wirePair pair) =
      (NativePrefixCodec.product rawMatrixCodec rawMatrixCodec).encode pair := by
  change NativeGoldPcsWire.matrixCodec.encode (wireMatrix pair.1) ++
      NativeGoldPcsWire.matrixCodec.encode (wireMatrix pair.2) = _
  rw [wireMatrix_encode, wireMatrix_encode]
  rfl

def wireVector {A B : Type} (f : A → B) (words : NativePrefixCodec.Vector A) :
    NativePrefixCodec.Vector B :=
  ⟨words.val.map f, by simpa only [List.length_map] using words.property⟩

private theorem wireVector_encode {A B : Type} (left : Codec A) (right : Codec B)
    (f : A → B) (preserved : ∀ word, right.encode (f word) = left.encode word)
    (words : NativePrefixCodec.Vector A) :
    (vector right).encode (wireVector f words) = (vector left).encode words := by
  simp only [vector, wireVector, List.length_map, List.flatMap_map, preserved]

def wireQuery (query : RawQuery) : NativeGoldPcsWire.Query := wireVector wirePair query

theorem wireQuery_encode (query : RawQuery) :
    NativeGoldPcsWire.queryCodec.encode (wireQuery query) =
      (vector (NativePrefixCodec.product rawMatrixCodec rawMatrixCodec)).encode query :=
  wireVector_encode _ _ _ wirePair_encode query

def frame (context root : Digest) (queries : BatchQueries) (claims : BatchClaims) : TranscriptFrame.Frame :=
  ⟨1, NativeTranscript.utf8 "mw batched row-code v1",
    List.ofFn context ++ List.ofFn root ++ batchQueriesCodec.encode queries ++ batchClaimsCodec.encode claims⟩

theorem frame_sources (context root : Digest) (queries : BatchQueries) (claims : BatchClaims) :
    NativeRootInputView.frameSources (frame context root queries claims) = some [(context, root)] := by
  let wire : NativeGoldBatchMessage.Data := ⟨context, root, wireVector wireQuery queries, wireVector wireRow claims⟩
  have queryBytes := wireVector_encode _ _ _ wireQuery_encode queries
  have claimBytes := wireVector_encode _ _ _ wireRow_encode claims
  have same : frame context root queries claims = NativeGoldBatchExposure.frame wire := by
    unfold frame NativeGoldBatchExposure.frame
    rw [NativeGoldBatchMessage.encode]
    change TranscriptFrame.Frame.mk _ _ (_ ++ _ ++ batchQueriesCodec.encode queries ++ batchClaimsCodec.encode claims) =
      TranscriptFrame.Frame.mk _ _ (_ ++ _ ++ _ ++ _)
    rw [show (vector NativeGoldPcsWire.queryCodec).encode wire.queries = batchQueriesCodec.encode queries from queryBytes,
      show (vector NativeLookupRequestWire.rowCodec).encode wire.values = batchClaimsCodec.encode claims from claimBytes]
  rw [same]
  exact NativeRootInputView.batch_complete wire

theorem mentions (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (before after : List TranscriptFrame.Frame)
    (valid : ∀ entry ∈ before ++ frame context root queries claims :: after, TranscriptFrame.Valid entry) :
    (context, root) ∈ NativeParentLedger.direct
      (TranscriptFrame.encodeMany (before ++ frame context root queries claims :: after)) := by
  have parsed := NativeRootInputView.raw_complete _ valid
  have included := NativeRootInputView.recognized_sources (before ++ frame context root queries claims :: after)
    (frame context root queries claims) (by simp) [(context, root)] (frame_sources context root queries claims)
  unfold NativeParentLedger.direct
  rw [parsed]
  exact included.subset (List.mem_singleton_self (context, root))

/-- A positive read of the framed BabyBear batch message records its root
checkpoint for all native heights. -/
theorem snapshot (dummy context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (before after : List TranscriptFrame.Frame)
    (valid : ∀ entry ∈ before ++ frame context root queries claims :: after, TranscriptFrame.Valid entry)
    (history : List Observation) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (observed : Observation.output
      (TranscriptFrame.encodeMany (before ++ frame context root queries claims :: after)) offset values ∈ history) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest, ∀ index : NativeMerkleShapeFamily.Height,
      ⟨(context, index), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2.checkpoints.checkpoints :=
  NativeRootFamilyHistory.direct_snapshot NativeBabyBearColumnAuthentication.encoding dummy history
    _ offset values positive observed (context, root) (mentions context root queries claims before after valid)

def randomFrames (g : NativeBrakedownParameters.Geometry) : List TranscriptFrame.Frame :=
  [⟨1, NativeTranscript.utf8 "typed request kind", TypedFieldRequest.kindBytes .vector⟩,
   ⟨1, NativeTranscript.utf8 "field challenge kind", NativeTranscript.utf8 "prime vector"⟩,
   ⟨4, NativeTranscript.utf8 "mw batch random linear test",
     TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
       TranscriptFrame.littleEndian 8 g.randomCount.val⟩]

theorem random_input (g : NativeBrakedownParameters.Geometry) (context root : Digest)
    (queries : BatchQueries) (claims : BatchClaims) (parent : NativeTranscript.Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before) :
    (NativeBabyBearBatchRandomLaw.phase g
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input =
      TranscriptFrame.encodeMany (before ++ frame context root queries claims :: randomFrames g) := by
  change (NativeTranscript.absorb
    (NativePrimeRequest.prepare (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims) .vector)
    4 (NativeTranscript.utf8 "mw batch random linear test") _).input = _
  rw [show (NativeTranscript.absorb
    (NativePrimeRequest.prepare (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims) .vector)
    4 (NativeTranscript.utf8 "mw batch random linear test")
    (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
      TranscriptFrame.littleEndian 8 g.randomCount.val)).input =
    (NativePrimeRequest.prepare (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims) .vector).input ++ _ from rfl,
    NativePrimeRequest.prepare_input]
  change ((parent.input ++ TranscriptFrame.encode (frame context root queries claims)) ++ _) ++ _ = _
  rw [encoded, SingleOpeningExposure.encodeMany_append]
  simp only [randomFrames, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]

theorem random_snapshot (g : NativeBrakedownParameters.Geometry) (dummy context root : Digest)
    (queries : BatchQueries) (claims : BatchClaims) (parent : NativeTranscript.Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ entry ∈ before ++ frame context root queries claims :: randomFrames g, TranscriptFrame.Valid entry)
    (history : List Observation) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (observed : Observation.output (NativeBabyBearBatchRandomLaw.phase g
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input offset values ∈ history) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest, ∀ index : NativeMerkleShapeFamily.Height,
      ⟨(context, index), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2.checkpoints.checkpoints := by
  rw [random_input g context root queries claims parent before encoded] at observed
  exact snapshot dummy context root queries claims before (randomFrames g) valid history offset values positive observed

theorem index_mentions_of_finished_random (g : NativeBrakedownParameters.Geometry) (fuel : ℕ)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (parent : NativeTranscript.Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (domain count : NativeUsizeMessage.Usize)
    (world : InputIndexedOracle.World) (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (finished : (OracleProgram.run (NativeBabyBearColumnChecks.batchRandom g fuel
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)) world).run.1 =
      .finished state next) :
    (context, root) ∈ NativeParentLedger.direct
      (NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses next raw)
        NativeGoldPcsColumns.label domain count) := by
  let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
  let responded := NativeBabyBearColumnChecks.bindBatchResponses next raw
  let prepared := NativeIndexRequest.prepare responded domain
  let indexBytes := TranscriptFrame.littleEndian 8 (count.val * 8)
  let requested := NativeTranscript.absorb prepared 2 NativeGoldPcsColumns.label indexBytes
  have collected := NativePrimeIndexExtension.prime_finished NativeFields.babyBearModulus fuel bound .vector
    (NativeTranscript.utf8 "mw batch random linear test") g.randomCount world (by decide +kernel) state next finished
  have response : NativeTranscriptExtension.Extends next responded :=
    NativeTranscriptExtension.absorb next 1 (NativeTranscript.utf8 "mw batch linear responses") _
      ⟨by change (NativeTranscript.utf8 "mw batch linear responses").length < _; decide +kernel, responseFits⟩
  have preparation : NativeTranscriptExtension.Extends responded prepared :=
    NativeTranscriptExtension.absorb responded 1 (NativeTranscript.utf8 "index domain") _
      ⟨by change (NativeTranscript.utf8 "index domain").length < _; decide +kernel,
       by change (TranscriptFrame.littleEndian 8 domain.val).length < _; rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩
  have index : NativeTranscriptExtension.Extends prepared requested :=
    NativeTranscriptExtension.absorb prepared 2 NativeGoldPcsColumns.label indexBytes
      ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel,
       by change (TranscriptFrame.littleEndian 8 (count.val * 8)).length < _;
          rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩
  obtain ⟨after, validAfter, bytes, _⟩ := collected.trans (response.trans (preparation.trans index))
  have key : requested.input = TranscriptFrame.encodeMany (before ++ frame context root queries claims :: after) := by
    rw [bytes, SingleOpeningExposure.encodeMany_append]
    change (parent.input ++ TranscriptFrame.encode (frame context root queries claims)) ++ _ = _
    rw [encoded]
    simp only [TranscriptFrame.encodeMany, List.append_assoc]
  have valid : ∀ entry ∈ before ++ frame context root queries claims :: after, TranscriptFrame.Valid entry := by
    intro entry member
    rcases List.mem_append.mp member with old | added
    · exact validBefore entry old
    · rcases List.mem_cons.mp added with rfl | tail
      · exact ⟨by change (NativeTranscript.utf8 "mw batched row-code v1").length < _; decide +kernel, batchFits⟩
      · exact validAfter entry tail
  change (context, root) ∈ NativeParentLedger.direct requested.input
  rw [key]
  exact mentions context root queries claims before after valid

/-- The exact first-read packet fixes a checkpoint that is retained in
every complete trace with that packet, including when the root had no
earlier positive read. -/
theorem checkpoint_at_first_read {A : Type} (program : OracleProgram.Program A)
    (world : InputIndexedOracle.World) (dummy context root : Digest) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    (mentioned : (context, root) ∈ NativeParentLedger.direct input) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ∀ other : InputIndexedOracle.World,
        (OracleProgram.runPrefix first.position program other).run =
          (OracleProgram.runPrefix first.position program world).run →
        ∀ height : NativeMerkleShapeFamily.Height,
          ⟨(context, height), ⟨root, log⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (OracleProgram.run program other).run.2).2.checkpoints.checkpoints := by
  obtain ⟨log, stable⟩ := NativeRootFamilyHistory.checkpoint_at_positive_read
    NativeBabyBearColumnAuthentication.encoding dummy
    (OracleProgram.runPrefix first.position program world).run.2 input (context, root) mentioned
  refine ⟨log, fun other same height => ?_⟩
  have selected : CausalStreamExposure.firstRead OracleProgramMachine.step
      (OracleProgram.runPrefix first.position program other).run = some input := by
    rw [same]
    exact first.selected
  obtain ⟨read, position⟩ := ProgramStreamReadCoverage.first program other first.position input selected
  let history := (OracleProgram.run program other).run.2
  have inside : read.position < history.length := (List.getElem?_eq_some_iff.mp read.outputAt).1
  have entry := (List.getElem?_eq_some_iff.mp read.outputAt).2
  have split := List.take_append_drop read.position history
  rw [List.drop_eq_getElem_cons inside, entry, ← read.history, position, congrArg Prod.snd same] at split
  have nonempty : InputIndexedOracle.bytes other input read.offset read.count ≠ [] := by
    intro empty
    have length := InputIndexedOracle.bytes_length other input read.offset read.count
    rw [empty, List.length_nil] at length
    exact (Nat.ne_of_gt read.positive) length.symm
  have recorded := stable read.offset _ nonempty (history.drop (first.position + 1)) height
  rw [split] at recorded
  exact recorded

def indexSuffix (receipt : Input) (raw : NativeBabyBearColumnChecks.RawBatchResponses)
    (domain count : NativeUsizeMessage.Usize) : List TranscriptFrame.Frame :=
  [⟨5, NativeTranscript.utf8 "mw batch random linear test", receipt⟩,
   ⟨1, NativeTranscript.utf8 "mw batch linear responses", NativeBabyBearColumnChecks.batchResponsesCodec.encode raw⟩,
   ⟨1, NativeTranscript.utf8 "index domain", TranscriptFrame.littleEndian 8 domain.val⟩,
   ⟨2, NativeGoldPcsColumns.label, TranscriptFrame.littleEndian 8 (count.val * 8)⟩]

/-- The complete native index key quotes the actual receipt of its random
collector, including all consumed rejected candidates. -/
theorem index_spelling_of_finished_random (g : NativeBrakedownParameters.Geometry) (fuel : ℕ)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (parent : NativeTranscript.Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (domain count : NativeUsizeMessage.Usize)
    (world : InputIndexedOracle.World) (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (finished : (OracleProgram.run (NativeBabyBearColumnChecks.batchRandom g fuel
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)) world).run.1 =
      .finished state next) :
    let fieldFrames := before ++ frame context root queries claims :: randomFrames g
    let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
    NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses next raw)
      NativeGoldPcsColumns.label domain count =
      TranscriptFrame.encodeMany (fieldFrames ++ indexSuffix receipt raw domain count) := by
  intro fieldFrames receipt
  let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
  let initial := NativeFieldVector.initial (NativeBabyBearBatchRandomLaw.phase g bound) g.randomCount.val
  obtain ⟨log, collected, completed, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
    g.randomCount.val (NativePrimeRequest.prepare bound .vector) (NativeTranscript.utf8 "mw batch random linear test")
    world state next finished
  have header := NativeFieldVector.header_preserved NativeFields.babyBearModulus fuel initial world
  change NativeFieldVector.execute NativeFields.babyBearModulus fuel initial world = (state, log) at collected
  rw [collected] at header
  have pending : state.phase.pending.input = TranscriptFrame.encodeMany fieldFrames :=
    (congrArg NativeTranscript.Transcript.input header.1).trans (random_input g context root queries claims parent before encoded)
  have label : state.phase.label = NativeTranscript.utf8 "mw batch random linear test" := header.2
  have nextInput : next.input = TranscriptFrame.encodeMany fieldFrames ++
      TranscriptFrame.encode ⟨5, NativeTranscript.utf8 "mw batch random linear test", receipt⟩ := by
    rw [completed]
    change state.phase.pending.input ++ TranscriptFrame.encode ⟨5, state.phase.label, receipt⟩ = _
    rw [pending, label]
  unfold NativePrequeryIndexLaw.requestInput NativeIndexRequest.prepare
    NativeBabyBearColumnChecks.bindBatchResponses NativeTranscript.appendBytes NativeTranscript.absorb
  rw [nextInput]
  simp only [SingleOpeningExposure.encodeMany_append, indexSuffix, TranscriptFrame.encodeMany,
    List.append_nil, List.append_assoc]

/-- Recover only the field request and its quoted receipt from the framed
index key. Query and response payloads may be decoded independently. -/
def fieldReceiptQuote (input : Input) : Option (Input × Input) := do
  let frames ← TranscriptFrame.decodeAll input
  match frames.reverse with
  | index :: domain :: response :: receipt :: field :: rest =>
    if index.kind = 2 ∧ index.label = NativeGoldPcsColumns.label ∧
       domain.kind = 1 ∧ domain.label = NativeTranscript.utf8 "index domain" ∧
       response.kind = 1 ∧ response.label = NativeTranscript.utf8 "mw batch linear responses" ∧
       receipt.kind = 5 ∧ receipt.label = NativeTranscript.utf8 "mw batch random linear test" ∧
       field.kind = 4 ∧ field.label = receipt.label then
      some (TranscriptFrame.encodeMany ((field :: rest).reverse), receipt.message)
    else none
  | _ => none

theorem fieldReceiptQuote_native (g : NativeBrakedownParameters.Geometry) (before : List TranscriptFrame.Frame)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (receipt : Input) (raw : NativeBabyBearColumnChecks.RawBatchResponses) (domain count : NativeUsizeMessage.Usize)
    (valid : ∀ entry ∈ (before ++ frame context root queries claims :: randomFrames g) ++
        indexSuffix receipt raw domain count, TranscriptFrame.Valid entry) :
    let frames := before ++ frame context root queries claims :: randomFrames g
    fieldReceiptQuote (TranscriptFrame.encodeMany (frames ++ indexSuffix receipt raw domain count)) =
      some (TranscriptFrame.encodeMany frames, receipt) := by
  intro frames
  unfold fieldReceiptQuote
  rw [TranscriptFrame.decodeAll_encodeMany _ valid]
  simp only [Option.bind_eq_bind, Option.bind_some, frames, indexSuffix, randomFrames, List.reverse_append,
    List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc, true_and, ite_true, List.reverse_reverse]

theorem fieldReceiptQuote_actual (g : NativeBrakedownParameters.Geometry) (fuel : ℕ)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (parent : NativeTranscript.Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (domain count : NativeUsizeMessage.Usize)
    (world : InputIndexedOracle.World) (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (finished : (OracleProgram.run (NativeBabyBearColumnChecks.batchRandom g fuel
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)) world).run.1 =
      .finished state next)
    (valid : ∀ entry ∈ (before ++ frame context root queries claims :: randomFrames g) ++
        indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1 raw domain count,
        TranscriptFrame.Valid entry) :
    fieldReceiptQuote (NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses next raw)
      NativeGoldPcsColumns.label domain count) =
      some ((NativeBabyBearBatchRandomLaw.phase g
        (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input,
        (NativeTranscript.receipt world state.phase.consumed).run.1) := by
  rw [index_spelling_of_finished_random g fuel context root queries claims parent before encoded raw domain count
    world state next finished, random_input g context root queries claims parent before encoded]
  exact fieldReceiptQuote_native g before context root queries claims _ raw domain count valid

open NativeBabyBearColumnChecks (QueryPair RawBatchResponses Responses bindBatchResponses
  prepareGroups prepareResponses verifyBatch verifyDraws matchingPositions)
open InputIndexedOracle (World law)
open OracleProgram (Program run runPrefix)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- Shared column lemma for native index reads. A verifier that accepts
every drawn column against its fixed response tuple receives the same
conditional bound for single and batch openings. -/
theorem conditional_draws_at_first_read_at_checkpoint {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64) (width : ℕ)
    (responses : Responses) (dummy context root : Digest) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label domain count))
    (log : MerkleTreeExtractor.QueryLog Input Digest)
    (fixed : ∀ other, (runPrefix first.position program other).run = (runPrefix first.position program world).run →
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program other).run.2).2.checkpoints.checkpoints)
    (columns : World → List NativeBabyBearColumnAuthentication.Column) :
    let past := fun other => runPrefix first.position program other
    let draws := NativeIndexFirstReadLaw.values g.height parent NativeGoldPcsColumns.label domain count
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ draw, draws other = some draw ∧
        (run (verifyDraws g width responses root draw (columns other)) other).run.2.Sublist (run program other).run.2 ∧
        (run (verifyDraws g width responses root draw (columns other)) other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
          NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (run program other).run.2).2} ≤
      (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 ^ g.height)) ^ count.val := by
  intro past draws
  let fits := fun draw : Fin count.val → Fin (2 ^ g.height) =>
    ∀ i, draw i ∈ matchingPositions g width responses dummy root log
  let accepted := fun other => ∃ draw, draws other = some draw ∧
    (run (verifyDraws g width responses root draw (columns other)) other).run.2.Sublist (run program other).run.2 ∧
    (run (verifyDraws g width responses root draw (columns other)) other).run.1 = true ∧
    ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2
  let replay := OracleProgram.prefix_replay first.position program
  change (law[|{other | (past other).run = (past world).run}]) {other | accepted other} ≤ _
  rw [NativeShakeProjection.conditional_event_congr replay world accepted
    (fun other => (past other).run = (past world).run ∧ accepted other)
    (fun _ same => ⟨fun result => ⟨same, result⟩, And.right⟩)]
  refine (measure_mono (t := {other | (draws other).elim False fits}) ?_).trans ?_
  · rintro other ⟨same, draw, drawn, logged, checked, safe⟩
    simp only [Set.mem_ofPred_eq, drawn, Option.elim_some]
    intro i
    obtain ⟨column, _, checkedColumn, logColumn⟩ :=
      NativeBabyBearColumnChecks.verifyDraws_covers g width responses root draw (columns other) other checked i
    rw [NativeBabyBearColumnChecks.verify_run] at checkedColumn logColumn
    simp only [Bool.and_eq_true] at checkedColumn
    have recovered : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height (draw i)) = some column.values :=
      NativeBabyBearColumnAuthentication.accepted_payload_at_recorded_checkpoint dummy context root
        ⟨g.height, heightFits⟩ (draw i) column other (run program other).run.2
        ((OracleProgram.run_replay program).truthful other) (logColumn.trans logged)
        checkedColumn.1 log (fixed other same) safe
    simp only [matchingPositions, Finset.mem_filter, Finset.mem_univ, true_and, recovered, Option.elim_some]
    exact checkedColumn.2
  · change (law[|{other | (past other).run = (past world).run}])
      {other | (NativeIndexFirstReadLaw.values g.height parent NativeGoldPcsColumns.label domain count other).elim
        False fits} ≤ _
    rw [NativeIndexFirstReadLaw.conditional_uniform OracleProgramMachine.step replay world g.height
      parent NativeGoldPcsColumns.label domain count valid power first.selected fits]
    simpa only [fits, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      (ColumnOpening.probability_all_draws_in (matchingPositions g width responses dummy root log) count.val).le

theorem conditional_draws_at_first_read {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64) (width : ℕ)
    (responses : Responses) (dummy context root : Digest) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label domain count))
    (mentioned : (context, root) ∈ NativeParentLedger.direct
      (NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label domain count))
    (columns : World → List NativeBabyBearColumnAuthentication.Column) :
    let past := fun other => runPrefix first.position program other
    let draws := NativeIndexFirstReadLaw.values g.height parent NativeGoldPcsColumns.label domain count
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      (∀ other, (past other).run = (past world).run →
        ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (run program other).run.2).2.checkpoints.checkpoints) ∧
      (law[|{other | (past other).run = (past world).run}])
        {other | ∃ draw, draws other = some draw ∧
          (run (verifyDraws g width responses root draw (columns other)) other).run.2.Sublist (run program other).run.2 ∧
          (run (verifyDraws g width responses root draw (columns other)) other).run.1 = true ∧
          ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
            NativeMerkleShapeFamily.shape
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (run program other).run.2).2} ≤
        (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 ^ g.height)) ^ count.val := by
  intro past draws
  obtain ⟨log, retain⟩ := checkpoint_at_first_read program world dummy context root _ first mentioned
  have fixed (other : World) (same : (past other).run = (past world).run) :=
    retain other same ⟨g.height, heightFits⟩
  exact ⟨log, fixed, conditional_draws_at_first_read_at_checkpoint program world g heightFits width responses
    dummy context root parent domain count valid power first log fixed columns⟩

/-- The ordered draws see a matching set fixed by their own first-read
packet. The same read can create the checkpoint it uses. -/
theorem conditional_batch_at_first_read {A : Type} {width : ℕ} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64)
    (coefficientBlocks leftVars : ℕ) (queries : List (List (QueryPair width)))
    (random : List NativeFieldRepresentation.BabyWord) (raw : RawBatchResponses)
    (assignments : List ℕ) (groups : List (List NativeFieldRepresentation.BabyWord × List NativeFieldRepresentation.BabyWord))
    (responses : Responses)
    (grouped : prepareGroups leftVars queries (raw.2.val.map Subtype.val) = some (assignments, groups))
    (prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width
      random raw.1.val groups = some responses)
    (dummy context root : Digest) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count))
    (mentioned : (context, root) ∈ NativeParentLedger.direct
      (NativePrequeryIndexLaw.requestInput (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count))
    (columns : World → List NativeBabyBearColumnAuthentication.Column) :
    let past := fun other => runPrefix first.position program other
    let batch := fun other => run (verifyBatch g coefficientBlocks leftVars queries random raw parent
      domain count root (columns other)) other
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      (∀ other, (past other).run = (past world).run →
        ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (run program other).run.2).2.checkpoints.checkpoints) ∧
      (law[|{other | (past other).run = (past world).run}])
        {other | (batch other).run.2.Sublist (run program other).run.2 ∧ (batch other).run.1 = true ∧
          ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
            NativeMerkleShapeFamily.shape
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (run program other).run.2).2} ≤
        (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 ^ g.height)) ^ count.val := by
  intro past batch
  obtain ⟨log, fixed, probability⟩ := conditional_draws_at_first_read program world g heightFits width responses dummy context root
    (bindBatchResponses parent raw) domain count valid power first mentioned columns
  refine ⟨log, fixed, (measure_mono ?_).trans probability⟩
  rintro other ⟨visible, ok, safe⟩
  obtain ⟨_, actualGroups, actualResponses, draw, foundGroups, foundResponses, drawn, checked, logged, _, _⟩ :=
    NativeBabyBearColumnChecks.verifyBatch_accepted g coefficientBlocks leftVars queries random raw parent
      domain count root (columns other) other ok
  rw [grouped] at foundGroups
  obtain ⟨_, sameGroups⟩ := Prod.mk.inj (Option.some.inj foundGroups)
  subst actualGroups
  rw [prepared] at foundResponses
  cases Option.some.inj foundResponses
  exact ⟨draw, drawn, logged.trans visible, checked, safe⟩

/-- Single-opening response acceptance is governed by the ordered-draw
law at the exact first read of its own atomic index key. -/
theorem conditional_single_at_first_read_at_checkpoint {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64)
    (width coefficientBlocks leftVars : ℕ) (query : List (QueryPair width)) (claim : Row)
    (random : List NativeFieldRepresentation.BabyWord) (raw : NativeBabyBearSingleOpening.Responses)
    (responses : Responses)
    (prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val
      [(NativeBabyBearColumnChecks.structuredWeights (query.take leftVars), raw.2.val)] = some responses)
    (dummy context root : Digest) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (NativeBabyBearSingleOpening.bindResponses parent raw)
        NativeGoldPcsColumns.label domain count))
    (log : MerkleTreeExtractor.QueryLog Input Digest)
    (fixed : ∀ other, (runPrefix first.position program other).run = (runPrefix first.position program world).run →
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program other).run.2).2.checkpoints.checkpoints)
    (columns : World → List NativeBabyBearColumnAuthentication.Column) :
    let past := fun other => runPrefix first.position program other
    let single := fun other => run (NativeBabyBearSingleOpening.verifyResponses g width coefficientBlocks leftVars query
      claim raw random parent count domain root (columns other)) other
    (law[|{other | (past other).run = (past world).run}])
      {other | (single other).run.2.Sublist (run program other).run.2 ∧ (single other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
          NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (run program other).run.2).2} ≤
      (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 ^ g.height)) ^ count.val := by
  intro past single
  have probability := conditional_draws_at_first_read_at_checkpoint program world g heightFits width responses dummy context root
    (NativeBabyBearSingleOpening.bindResponses parent raw) domain count valid power first log fixed columns
  refine (measure_mono ?_).trans probability
  rintro other ⟨visible, ok, safe⟩
  obtain ⟨actual, draw, found, drawn, checked, logged, _⟩ :=
    NativeBabyBearSingleOpening.verifyResponses_accepted g width coefficientBlocks leftVars query claim raw random parent
      count domain root (columns other) other ok
  rw [prepared] at found
  cases Option.some.inj found
  exact ⟨draw, drawn, logged.trans visible, checked, safe⟩

theorem conditional_single_at_first_read {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64)
    (width coefficientBlocks leftVars : ℕ) (query : List (QueryPair width)) (claim : Row)
    (random : List NativeFieldRepresentation.BabyWord) (raw : NativeBabyBearSingleOpening.Responses)
    (responses : Responses)
    (prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val
      [(NativeBabyBearColumnChecks.structuredWeights (query.take leftVars), raw.2.val)] = some responses)
    (dummy context root : Digest) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (NativeBabyBearSingleOpening.bindResponses parent raw)
        NativeGoldPcsColumns.label domain count))
    (mentioned : (context, root) ∈ NativeParentLedger.direct
      (NativePrequeryIndexLaw.requestInput (NativeBabyBearSingleOpening.bindResponses parent raw)
        NativeGoldPcsColumns.label domain count))
    (columns : World → List NativeBabyBearColumnAuthentication.Column) :
    let past := fun other => runPrefix first.position program other
    let single := fun other => run (NativeBabyBearSingleOpening.verifyResponses g width coefficientBlocks leftVars query
      claim raw random parent count domain root (columns other)) other
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      (∀ other, (past other).run = (past world).run →
        ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (run program other).run.2).2.checkpoints.checkpoints) ∧
      (law[|{other | (past other).run = (past world).run}])
        {other | (single other).run.2.Sublist (run program other).run.2 ∧ (single other).run.1 = true ∧
          ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
            NativeMerkleShapeFamily.shape
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (run program other).run.2).2} ≤
        (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 ^ g.height)) ^ count.val := by
  intro past single
  obtain ⟨log, retain⟩ := checkpoint_at_first_read program world dummy context root _ first mentioned
  have fixed (other : World) (same : (past other).run = (past world).run) :=
    retain other same ⟨g.height, heightFits⟩
  exact ⟨log, fixed, conditional_single_at_first_read_at_checkpoint program world g heightFits width coefficientBlocks
    leftVars query claim random raw responses prepared dummy context root parent domain count valid power first log fixed columns⟩

/-- A completed single-opening sampler outside the proximity event
supplies the numerical column bound for its actual encoded response. -/
theorem single_completed_far_column_rate (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (role : NativeBrakedownCalibration.Role) (heightEq : g.height = NativeBrakedownCalibration.height .babyBear role)
    (width fuel coefficientBlocks radius : ℕ)
    (radiusEq : radius = NativeBrakedownCalibration.radius .babyBear role)
    (supported : g.height ≤ 26) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth) (matrixSize : g.randomCount.val = width * g.rows)
    (parent : NativeTranscript.Transcript) (world : World) (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (finished : (run (NativeBabyBearSingleOpening.random g fuel parent) world).run.1 = .finished state next)
    (raw : NativeBabyBearSingleOpening.Responses)
    (groups : List (List NativeFieldRepresentation.BabyWord × List NativeFieldRepresentation.BabyWord))
    (responses : Responses)
    (prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width
      (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
      raw.1.val groups = some responses)
    (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest) (draws : ℕ) (quota : 544 ≤ draws) :
    let fieldPhase := NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    ¬(NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel width g.rows fieldPhase world).elim False
      (fun matrix => ∀ lane, Code.distFromCode
        (StructuredOpening.combine (matrix lane) (NativeBabyBearColumnChecks.snapshotWord g dummy root log))
        (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → NativeFields.BabyBear)) ≤ radius) →
    (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 : ENNReal)^g.height)^draws ≤
      (1 : ENNReal)/2^141 := by
  intro fieldPhase domain code outside
  have responseEq := (NativeBabyBearColumnChecks.prepareResponses_spec _ _ _ _ _ _ _ _ _ prepared).2.2.2.2.2
  have randomEq : responses.random = state.values.map
      (fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)) :=
    congrArg NativeBabyBearColumnChecks.Responses.random responseEq
  have encodingEq : responses.test =
      NativeBabyBearColumnChecks.encodeResponses g.height g.columns coefficientBlocks g.blockWidth width raw.1.val :=
    congrArg NativeBabyBearColumnChecks.Responses.test responseEq
  have sparse := NativeBabyBearBatchRandomLaw.finished_outside_proximity_matching_bound_at_label g width fuel
    g.columns coefficientBlocks radius supported enough stride matrixSize parent NativeBabyBearSingleFieldInput.label
    world state next finished responses raw.1.val randomEq encodingEq dummy root log outside
  apply NativeBabyBearBatchRandomLaw.calibrated_matching_draw_rate role g.height _ draws heightEq quota
  exact Or.inr (radiusEq ▸ sparse)

/-- A completed BabyBear field request with a previously read receipt key
fixes a 36-byte candidate prefix whenever at least nine samples are needed. -/
theorem completed_receipt_prefix_guess (g : NativeBrakedownParameters.Geometry)
    (parent : NativeTranscript.Transcript) (label : Input) (world : World) (fuel : ℕ)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (finished : (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) world).run.1 = .finished state next)
    (enough : 9 ≤ g.randomCount.val) (history : List Observation)
    (seen : CausalStreamExposure.seen history (NativeFieldReceipt.input state.phase) = true) :
    InputIndexedOracle.block world (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input 0 36 ∈
      NativeReceiptPrefixView.guesses 36 history := by
  let phase := NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount
  obtain ⟨log, collected, _, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
    g.randomCount.val (NativePrimeRequest.prepare parent .vector)
    label world state next finished
  change NativeFieldVector.execute NativeFields.babyBearModulus fuel
    (NativeFieldVector.initial phase g.randomCount.val) world = (state, log) at collected
  have finishedStatus := NativeFieldVector.request_status NativeFields.babyBearModulus fuel
    (NativePrimeRequest.prepare parent .vector) label g.randomCount.val world
  change NativeFieldVector.StatusValid (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) world).run.1 at finishedStatus
  rw [finished] at finishedStatus
  have complete : (NativeFieldVector.execute NativeFields.babyBearModulus fuel
      (NativeFieldVector.initial phase g.randomCount.val) world).1.remaining = 0 := by
    rw [collected]
    exact finishedStatus
  have coherent : NativeTranscript.Coherent world phase := by
    exact NativeTranscript.begin_coherent world _ _ _ _
  have budget : 36 ≤ CanonicalByteSampler.byteCount NativeFields.babyBearModulus * g.randomCount.val := by
    rw [show CanonicalByteSampler.byteCount NativeFields.babyBearModulus = 4 by decide +kernel]
    omega
  obtain ⟨tail, spelling⟩ := NativeFieldConsumedPrefix.completed_prefix NativeFields.babyBearModulus
    fuel g.randomCount.val phase world coherent complete 36 budget
  rw [collected] at spelling
  obtain ⟨position, known⟩ := NativeEarlyReceiptBound.seen_coordinate history _ seen
  change (.inl (NativeReceiptPrefixView.key state.phase.consumed, position) : InputIndexedOracle.Coordinate) ∈
    ObservationReplay.footprint history at known
  rw [show state.phase.consumed = _ from spelling] at known
  exact NativeReceiptPrefixView.known_prefix 36 _ tail position history known

/-- A prequery using an already-read receipt key is charged against the
number of prefix guesses in the first-index packet, for arbitrary fuel. -/
theorem conditional_seen_receipt_bound {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (g : NativeBrakedownParameters.Geometry) (parent : NativeTranscript.Transcript) (label : Input)
    (enough : 9 ≤ g.randomCount.val)
    (unseen : CausalStreamExposure.seen (past world).run.2
      (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input = false) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next,
        (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) other).run.1 = .finished state next ∧
        CausalStreamExposure.seen (past world).run.2 (NativeFieldReceipt.input state.phase) = true} ≤
      ((NativeReceiptPrefixView.guesses 36 (past world).run.2).card : ENNReal) / (256 : ENNReal)^36 := by
  refine (measure_mono (t := {other | InputIndexedOracle.block other
    (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input 0 36 ∈
      NativeReceiptPrefixView.guesses 36 (past world).run.2}) ?_).trans ?_
  · rintro other ⟨fuel, state, next, finished, seen⟩
    exact completed_receipt_prefix_guess g parent label other fuel state next finished enough _ seen
  · exact (NativeEarlyReceiptPrefixRisk.fresh_targets replay world _ 36 _ unseen).le

def receiptCollector (g : NativeBrakedownParameters.Geometry)
    (parent : NativeTranscript.Transcript) (label : Input) (fuel : ℕ) : Program NativeFieldVector.State :=
  NativeFieldVector.collect NativeFields.babyBearModulus fuel
    (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount) g.randomCount.val)

def freshReceiptAfter (history : List Observation) (state : NativeFieldVector.State)
    (quote : Input) (world : World) : Prop :=
  state.remaining = 0 ∧
    CausalStreamExposure.seen history (NativeReceiptPrefixView.key state.phase.consumed) = false ∧
    (NativeTranscript.receipt world state.phase.consumed).run.1 = quote

theorem freshReceiptAfter_measurable (history : List Observation) (state : NativeFieldVector.State)
    (quote : Input) : MeasurableSet {world | freshReceiptAfter history state quote world} := by
  by_cases complete : state.remaining = 0
  · by_cases unseen : CausalStreamExposure.seen history (NativeReceiptPrefixView.key state.phase.consumed) = false
    · simp only [freshReceiptAfter, complete, unseen, true_and]
      simpa only [NativeTranscriptProgram.run_receipt] using
        OracleExecutionLaw.event_measurable (OracleProgram.run_replay (NativeTranscriptProgram.receipt state.phase.consumed))
          (fun result => result.1 = quote)
    · simp [freshReceiptAfter, unseen]
  · simp [freshReceiptAfter, complete]

/-- The adaptive receipt key stays fresh after retaining the entire collector run. -/
theorem conditional_fresh_receipt_at_fuel {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (g : NativeBrakedownParameters.Geometry) (parent : NativeTranscript.Transcript) (label : Input)
    (apart : ∀ consumed, (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input ≠ NativeReceiptPrefixView.key consumed)
    (quote : Input) (fuel : ℕ) :
    (law[|{other | (past other).run = (past world).run}])
      {other | freshReceiptAfter (past other).run.2 (run (receiptCollector g parent label fuel) other).run.1 quote other} ≤
      1 / (2 : ENNReal)^512 := by
  let extended := OracleProgramHistory.extend past (fun _ => receiptCollector g parent label fuel)
  have refined : ObservationReplay.Replayable extended := OracleProgramHistory.replay replay _
  have measurable : MeasurableSet {other |
      freshReceiptAfter (past other).run.2 (run (receiptCollector g parent label fuel) other).run.1 quote other} :=
    OracleProgramHistory.event_measurable refined
      (fun packet other => freshReceiptAfter packet.1.1.2 packet.1.2 quote other)
      (fun packet => freshReceiptAfter_measurable packet.1.1.2 packet.1.2 quote)
  have retained (current : World) :
      (law[|{other | (extended other).run = (extended current).run}])
        {other | freshReceiptAfter (past other).run.2 (run (receiptCollector g parent label fuel) other).run.1 quote other} ≤
        1 / (2 : ENNReal)^512 := by
    let state := (run (receiptCollector g parent label fuel) current).run.1
    let key := NativeReceiptPrefixView.key state.phase.consumed
    rw [NativeShakeProjection.conditional_event_congr refined current _
      (fun other => freshReceiptAfter (past current).run.2 state quote other)]
    · by_cases complete : state.remaining = 0
      · by_cases unseen : CausalStreamExposure.seen (past current).run.2 key = false
        · have fresh : CausalStreamExposure.seen (extended current).run.2 key = false := by
            unfold extended
            rw [OracleProgramHistory.run_extend, receiptCollector, NativeFieldVector.run_collect]
            exact NativeFieldObservationScope.unseen_after_collect NativeFields.babyBearModulus fuel
              (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount) g.randomCount.val)
              current _ _ unseen (apart _)
          have probability := OracleSeedGuessing.fresh_seed_targets refined current key {NativeFreshReceiptDigest.digest quote}
            (fun position => CausalStreamExposure.unseen_coordinates _ _ fresh position.val)
          simp only [Finset.card_singleton, Finset.mem_singleton, Nat.cast_one] at probability
          refine (measure_mono ?_).trans probability.le
          intro other matching
          exact (NativeFreshReceiptDigest.digest_receipt other state.phase.consumed).symm.trans
            (congrArg NativeFreshReceiptDigest.digest matching.2.2)
        · change ¬ CausalStreamExposure.seen (past current).run.2 (NativeReceiptPrefixView.key state.phase.consumed) = false at unseen
          simp [freshReceiptAfter, unseen]
      · simp [freshReceiptAfter, complete]
    · intro other same
      have values := congrArg Prod.fst same
      change freshReceiptAfter (extended other).run.1.1.2 (extended other).run.1.2 quote other ↔
        freshReceiptAfter (extended current).run.1.1.2 (extended current).run.1.2 quote other
      rw [values]
  have positive : law {other | (past other).run = (past world).run} ≠ 0 := by
    rw [ObservationReplay.fiber_eq_assignment replay world]
    exact OraclePosterior.assignment_ne_zero _ _
  let := cond_isProbabilityMeasure (μ := law) positive
  rw [OracleHistoryComposition.refinement_event replay refined (fun packet => packet.1.1)
    (fun _ => rfl) world _ measurable]
  calc
    _ ≤ ∫⁻ _other, (1 / (2 : ENNReal)^512) ∂law[|{other | (past other).run = (past world).run}] :=
      lintegral_mono retained
    _ = _ := by simp

/-- A single digest charge covers every completion fuel because a completed
collector retains the same state under extra fuel. -/
theorem conditional_fresh_receipt_bound {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (g : NativeBrakedownParameters.Geometry) (parent : NativeTranscript.Transcript) (label : Input)
    (apart : ∀ consumed, (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input ≠ NativeReceiptPrefixView.key consumed)
    (quote : Input) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, freshReceiptAfter (past other).run.2 (run (receiptCollector g parent label fuel) other).run.1 quote other} ≤
      1 / (2 : ENNReal)^512 := by
  let event (fuel : ℕ) : Set World := {other |
    freshReceiptAfter (past other).run.2 (run (receiptCollector g parent label fuel) other).run.1 quote other}
  have growing : Monotone event := by
    intro first second ordered other member
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    change freshReceiptAfter _ (run (receiptCollector g parent label first) other).run.1 _ _ at member
    change freshReceiptAfter _ (run (receiptCollector g parent label (first + extra)) other).run.1 _ _
    simp only [receiptCollector, NativeFieldVector.run_collect] at member ⊢
    rw [NativeFieldVector.execute_add]
    dsimp only
    rw [NativeFieldVector.execute_complete NativeFields.babyBearModulus extra _ other member.1]
    exact member
  have union : {other | ∃ fuel, freshReceiptAfter (past other).run.2
      (run (receiptCollector g parent label fuel) other).run.1 quote other} = ⋃ fuel, event fuel := by
    ext other
    simp [event]
  rw [union, growing.measure_iUnion]
  exact iSup_le (fun fuel => conditional_fresh_receipt_at_fuel replay world g parent label apart quote fuel)

/-- Bound a quoted native receipt on the fresh-key branch, with the quote
and history fixed at the packet and no bound on the completion fuel. -/
theorem conditional_finished_fresh_receipt_bound {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (g : NativeBrakedownParameters.Geometry) (parent : NativeTranscript.Transcript) (label : Input)
    (frames : List TranscriptFrame.Frame)
    (encoded : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input = TranscriptFrame.encodeMany frames)
    (valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry) (quote : Input) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next,
        (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) other).run.1 = .finished state next ∧
        CausalStreamExposure.seen (past world).run.2 (NativeFieldReceipt.input state.phase) = false ∧
        (NativeTranscript.receipt other state.phase.consumed).run.1 = quote} ≤
      1 / (2 : ENNReal)^512 := by
  have apart (consumed : Input) :
      (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input ≠ NativeReceiptPrefixView.key consumed := by
    intro equal
    have decoded := TranscriptFrame.decodeAll_encodeMany frames valid
    rw [← encoded, equal,
      show NativeReceiptPrefixView.key consumed = NativeTranscript.utf8 "HasteBoots consumed field bytes v1" ++ consumed from rfl,
      NativeTranscript.receipt_decode_rejected] at decoded
    cases decoded
  let event (history : List Observation) (other : World) := ∃ fuel state next,
    (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) other).run.1 = .finished state next ∧
    CausalStreamExposure.seen history (NativeFieldReceipt.input state.phase) = false ∧
    (NativeTranscript.receipt other state.phase.consumed).run.1 = quote
  change (law[|{other | (past other).run = (past world).run}]) {other | event (past world).run.2 other} ≤ _
  rw [NativeShakeProjection.conditional_event_congr replay world _ (fun other => event (past other).run.2 other)
    (fun other same => by rw [same])]
  refine (measure_mono ?_).trans (conditional_fresh_receipt_bound replay world g parent label apart quote)
  rintro other ⟨fuel, state, next, finished, unseen, matchingQuote⟩
  obtain ⟨log, collected, _, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
    g.randomCount.val (NativePrimeRequest.prepare parent .vector)
    label other state next finished
  have status := NativeFieldVector.request_status NativeFields.babyBearModulus fuel
    (NativePrimeRequest.prepare parent .vector) label g.randomCount.val other
  change NativeFieldVector.StatusValid (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) other).run.1 at status
  rw [finished] at status
  refine ⟨fuel, ?_⟩
  rw [receiptCollector, NativeFieldVector.run_collect]
  change NativeFieldVector.execute NativeFields.babyBearModulus fuel
    (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount) g.randomCount.val) other = (state, log) at collected
  rw [collected]
  exact ⟨status, unseen, matchingQuote⟩

/-- The receipt quoted at a first read has one charge for keys already
seen in that packet and one for fresh keys. -/
theorem conditional_finished_receipt_bound_at_label {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (g : NativeBrakedownParameters.Geometry) (parent : NativeTranscript.Transcript) (label : Input)
    (frames : List TranscriptFrame.Frame)
    (encoded : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input = TranscriptFrame.encodeMany frames)
    (valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry)
    (enough : 9 ≤ g.randomCount.val)
    (unseen : CausalStreamExposure.seen (past world).run.2
      (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input = false) (quote : Input) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next,
        (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) other).run.1 = .finished state next ∧
        (NativeTranscript.receipt other state.phase.consumed).run.1 = quote} ≤
      ((NativeReceiptPrefixView.guesses 36 (past world).run.2).card : ENNReal) / (256 : ENNReal)^36 +
      1 / (2 : ENNReal)^512 := by
  let seenKey : Set World := {other | ∃ fuel state next,
    (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) other).run.1 = .finished state next ∧
    CausalStreamExposure.seen (past world).run.2 (NativeFieldReceipt.input state.phase) = true}
  let freshKey : Set World := {other | ∃ fuel state next,
    (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) other).run.1 = .finished state next ∧
    CausalStreamExposure.seen (past world).run.2 (NativeFieldReceipt.input state.phase) = false ∧
    (NativeTranscript.receipt other state.phase.consumed).run.1 = quote}
  calc
    _ ≤ (law[|{other | (past other).run = (past world).run}]) (seenKey ∪ freshKey) := by
      apply measure_mono
      rintro other ⟨fuel, state, next, finished, matchingQuote⟩
      cases seen : CausalStreamExposure.seen (past world).run.2 (NativeFieldReceipt.input state.phase) with
      | false => exact Or.inr ⟨fuel, state, next, finished, seen, matchingQuote⟩
      | true => exact Or.inl ⟨fuel, state, next, finished, seen⟩
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add
      (conditional_seen_receipt_bound replay world g parent label enough unseen)
      (conditional_finished_fresh_receipt_bound replay world g parent label frames encoded valid quote))

theorem conditional_finished_receipt_bound {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (g : NativeBrakedownParameters.Geometry) (parent : NativeTranscript.Transcript)
    (frames : List TranscriptFrame.Frame)
    (encoded : (NativeBabyBearBatchRandomLaw.phase g parent).pending.input = TranscriptFrame.encodeMany frames)
    (valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry)
    (enough : 9 ≤ g.randomCount.val)
    (unseen : CausalStreamExposure.seen (past world).run.2
      (NativeBabyBearBatchRandomLaw.phase g parent).pending.input = false) (quote : Input) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next,
        (run (NativeBabyBearColumnChecks.batchRandom g fuel parent) other).run.1 = .finished state next ∧
        (NativeTranscript.receipt other state.phase.consumed).run.1 = quote} ≤
      ((NativeReceiptPrefixView.guesses 36 (past world).run.2).card : ENNReal) / (256 : ENNReal)^36 +
      1 / (2 : ENNReal)^512 :=
  conditional_finished_receipt_bound_at_label replay world g parent
    (NativeTranscript.utf8 "mw batch random linear test") frames encoded valid enough unseen quote

/-- Parameters for interpreting a fixed receipt quote as a BabyBear field request. -/
structure ReceiptQuote where
  geometry : NativeBrakedownParameters.Geometry
  parent : NativeTranscript.Transcript
  frames : List TranscriptFrame.Frame
  label : Input
  encoded : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label geometry.randomCount).pending.input = TranscriptFrame.encodeMany frames
  valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry
  enough : 9 ≤ geometry.randomCount.val
  quote : Input

def ReceiptQuote.matchesAt (view : ReceiptQuote) (fuel : ℕ) (world : World) : Prop :=
  ∃ state next,
    (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel view.parent .vector view.label view.geometry.randomCount) world).run.1 = .finished state next ∧
    (NativeTranscript.receipt world state.phase.consumed).run.1 = view.quote

theorem ReceiptQuote.matchesAt_measurable (view : ReceiptQuote) (fuel : ℕ) :
    MeasurableSet {world | view.matchesAt fuel world} := by
  apply (OracleProgramHistory.event_measurable
    (OracleProgram.run_replay (NativePrimeRequest.request NativeFields.babyBearModulus fuel view.parent .vector view.label view.geometry.randomCount))
    (fun packet world => ∃ state next, packet.1 = .finished state next ∧
      (NativeTranscript.receipt world state.phase.consumed).run.1 = view.quote))
  intro packet
  rcases packet with ⟨result, log⟩
  cases result with
  | suspended state => simp
  | finished state next =>
    have matching : {world | ∃ candidate transcript, NativeFieldVector.Status.finished state next =
        .finished candidate transcript ∧
        (NativeTranscript.receipt world candidate.phase.consumed).run.1 = view.quote} =
        {world | (NativeTranscript.receipt world state.phase.consumed).run.1 = view.quote} := by
      ext world
      constructor
      · rintro ⟨candidate, transcript, equal, quoted⟩
        cases equal
        exact quoted
      · exact fun quoted => ⟨state, next, rfl, quoted⟩
    change MeasurableSet {world | ∃ candidate transcript, NativeFieldVector.Status.finished state next =
      .finished candidate transcript ∧ (NativeTranscript.receipt world candidate.phase.consumed).run.1 = view.quote}
    rw [matching]
    simpa only [NativeTranscriptProgram.run_receipt] using
      OracleExecutionLaw.event_measurable (OracleProgram.run_replay (NativeTranscriptProgram.receipt state.phase.consumed))
        (fun result => result.1 = view.quote)

def ReceiptQuote.ready (view : ReceiptQuote) (log : List Observation) : Prop :=
  CausalStreamExposure.seen log (NativePrimeRequest.phase NativeFields.babyBearModulus view.parent .vector view.label view.geometry.randomCount).pending.input = false

def receiptQuoteEvent {P : Type} (select : P × List Observation → Option ReceiptQuote)
    (packet : P × List Observation) (world : World) : Prop :=
  match select packet with
  | none => False
  | some view => view.ready packet.2 ∧ ∃ fuel, view.matchesAt fuel world

noncomputable def receiptQuoteRate (count : ℕ) : ENNReal :=
  (count : ENNReal) / (256 : ENNReal)^36 + 1 / (2 : ENNReal)^512

noncomputable def receiptQuoteCharge {P : Type} (select : P × List Observation → Option ReceiptQuote)
    (packet : P × List Observation) : ENNReal := by
  classical
  exact match select packet with
  | none => 0
  | some view => if view.ready packet.2 then receiptQuoteRate (NativeReceiptPrefixView.guesses 36 packet.2).card else 0

theorem receiptQuoteEvent_measurable {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (select : P × List Observation → Option ReceiptQuote) :
    MeasurableSet {world | receiptQuoteEvent select (past world).run world} := by
  apply OracleProgramHistory.event_measurable replay
  intro packet
  cases selected : select packet with
  | none => simp [receiptQuoteEvent, selected]
  | some view =>
    by_cases ready : view.ready packet.2
    · have union : {world | receiptQuoteEvent select packet world} = ⋃ fuel, {world | view.matchesAt fuel world} := by
        ext world
        simp [receiptQuoteEvent, selected, ready]
      rw [union]
      exact MeasurableSet.iUnion view.matchesAt_measurable
    · simp [receiptQuoteEvent, selected, ready]

theorem conditional_receiptQuoteEvent {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (select : P × List Observation → Option ReceiptQuote)
    (world : World) :
    (law[|{other | (past other).run = (past world).run}])
      {other | receiptQuoteEvent select (past other).run other} ≤ receiptQuoteCharge select (past world).run := by
  rw [NativeShakeProjection.conditional_event_congr replay world _
    (receiptQuoteEvent select (past world).run) (fun other same => by rw [same])]
  cases selected : select (past world).run with
  | none => simp [receiptQuoteEvent, receiptQuoteCharge, selected]
  | some view =>
    by_cases ready : view.ready (past world).run.2
    · simpa only [receiptQuoteEvent, receiptQuoteCharge, selected, ready, true_and, ite_true, ReceiptQuote.matchesAt,
        receiptQuoteRate] using conditional_finished_receipt_bound_at_label replay world view.geometry view.parent view.label view.frames
          view.encoded view.valid view.enough ready view.quote
    · simp [receiptQuoteEvent, receiptQuoteCharge, selected, ready]

/-- Average the charge for a quote selected from the actual replayable packet. -/
theorem averaged_receiptQuoteEvent {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (select : P × List Observation → Option ReceiptQuote) :
    law {world | receiptQuoteEvent select (past world).run world} ≤
      ∫⁻ world, receiptQuoteCharge select (past world).run ∂law := by
  rw [OracleHistoryComposition.average_event replay law _ (receiptQuoteEvent_measurable replay select)]
  exact lintegral_mono (conditional_receiptQuoteEvent replay select)

/-- Sum receipt charges over an unrestricted sequence of replayable histories. -/
theorem receiptQuote_lifetime_le {P : Type} (past : ℕ → World → NativeTranscript.Execution P)
    (replay : ∀ fuel, ObservationReplay.Replayable (past fuel))
    (select : P × List Observation → Option ReceiptQuote) :
    law {world | ∃ fuel, receiptQuoteEvent select (past fuel world).run world} ≤
      ∫⁻ world, (∑' fuel, receiptQuoteCharge select (past fuel world).run) ∂law := by
  have union : {world | ∃ fuel, receiptQuoteEvent select (past fuel world).run world} =
      ⋃ fuel, {world | receiptQuoteEvent select (past fuel world).run world} := by
    ext world
    simp
  rw [union]
  calc
    _ ≤ ∑' fuel, law {world | receiptQuoteEvent select (past fuel world).run world} := measure_iUnion_le _
    _ ≤ ∑' fuel, ∫⁻ world, receiptQuoteCharge select (past fuel world).run ∂law :=
      ENNReal.tsum_le_tsum (fun fuel => averaged_receiptQuoteEvent (replay fuel) select)
    _ = _ := (lintegral_tsum (fun fuel =>
      (OracleExecutionLaw.score_measurable (replay fuel) (receiptQuoteCharge select)).aemeasurable)).symm

/-- Select a BabyBear receipt only when the proposed field parameters agree
with the field key and receipt actually quoted in the next first read. -/
noncomputable def selectReceiptQuote {S A : Type} (step : S → OracleMachine.Command S A)
    (candidate : (S ⊕ A) × List Observation → Option ReceiptQuote)
    (packet : (S ⊕ A) × List Observation)
    (decode : Input → Option (Input × Input) := fieldReceiptQuote) : Option ReceiptQuote := by
  classical
  exact do
    let input ← CausalStreamExposure.firstRead step packet
    let decoded ← decode input
    let view ← candidate packet
    if decoded = ((NativePrimeRequest.phase NativeFields.babyBearModulus view.parent .vector view.label view.geometry.randomCount).pending.input, view.quote)
      then some view else none

theorem selectReceiptQuote_of_actual {S A : Type} (step : S → OracleMachine.Command S A)
    (candidate : (S ⊕ A) × List Observation → Option ReceiptQuote)
    (packet : (S ⊕ A) × List Observation) (view : ReceiptQuote) (input : Input)
    (first : CausalStreamExposure.firstRead step packet = some input)
    (selected : candidate packet = some view)
    (linked : fieldReceiptQuote input =
      some ((NativePrimeRequest.phase NativeFields.babyBearModulus view.parent .vector view.label view.geometry.randomCount).pending.input, view.quote)) :
    selectReceiptQuote step candidate packet = some view := by
  simp [selectReceiptQuote, first, selected, linked]

theorem receiptQuoteEvent_of_actual {S A : Type} (step : S → OracleMachine.Command S A)
    (candidate : (S ⊕ A) × List Observation → Option ReceiptQuote)
    (packet : (S ⊕ A) × List Observation) (view : ReceiptQuote) (input : Input)
    (first : CausalStreamExposure.firstRead step packet = some input)
    (selected : candidate packet = some view)
    (linked : fieldReceiptQuote input =
      some ((NativePrimeRequest.phase NativeFields.babyBearModulus view.parent .vector view.label view.geometry.randomCount).pending.input, view.quote))
    (ready : view.ready packet.2) (world : World) (fuel : ℕ)
    (matching : view.matchesAt fuel world) :
    receiptQuoteEvent (selectReceiptQuote step candidate) packet world := by
  rw [receiptQuoteEvent, selectReceiptQuote_of_actual step candidate packet view input first selected linked]
  exact ⟨ready, fuel, matching⟩

theorem receiptPhase_input (g : NativeBrakedownParameters.Geometry) (parent : NativeTranscript.Transcript) :
    (NativeBabyBearBatchRandomLaw.phase g parent).pending.input =
      parent.input ++ TranscriptFrame.encodeMany (randomFrames g) := by
  change (NativeTranscript.absorb (NativePrimeRequest.prepare parent .vector) 4
    (NativeTranscript.utf8 "mw batch random linear test") _).input = _
  unfold NativeTranscript.absorb
  rw [NativePrimeRequest.prepare_input]
  simp [randomFrames, TranscriptFrame.encodeMany, List.append_assoc]

/-- Recover the batch parent from the exact field-key bytes. The geometry
and profile come from the trusted configuration. -/
noncomputable def decodeReceiptQuote (g : NativeBrakedownParameters.Geometry) (profile : Digest)
    (enough : 9 ≤ g.randomCount.val) (input : Input) : Option ReceiptQuote := by
  classical
  exact do
    let (fieldKey, quote) ← fieldReceiptQuote input
    let frames ← TranscriptFrame.decodeAll fieldKey
    let parent : NativeTranscript.Transcript := ⟨TranscriptFrame.encodeMany (frames.reverse.drop 3).reverse, profile⟩
    if checked : (NativeBabyBearBatchRandomLaw.phase g parent).pending.input = TranscriptFrame.encodeMany frames ∧
        ∀ entry ∈ frames, TranscriptFrame.Valid entry then
      some ⟨g, parent, frames, NativeTranscript.utf8 "mw batch random linear test", checked.1, checked.2, enough, quote⟩
    else none

theorem decodeReceiptQuote_native (g : NativeBrakedownParameters.Geometry) (enough : 9 ≤ g.randomCount.val)
    (parent : NativeTranscript.Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (receipt input : Input)
    (parsed : fieldReceiptQuote input = some (TranscriptFrame.encodeMany (before ++ randomFrames g), receipt))
    (valid : ∀ entry ∈ before ++ randomFrames g, TranscriptFrame.Valid entry) :
    decodeReceiptQuote g parent.profile enough input =
      some ⟨g, parent, before ++ randomFrames g, NativeTranscript.utf8 "mw batch random linear test", by
        change (NativeBabyBearBatchRandomLaw.phase g parent).pending.input = _
        rw [receiptPhase_input, encoded, SingleOpeningExposure.encodeMany_append], valid, enough, receipt⟩ := by
  have strip : (((before ++ randomFrames g).reverse).drop 3).reverse = before := by
    simp [randomFrames, List.reverse_append]
  have restored : (⟨TranscriptFrame.encodeMany before, parent.profile⟩ : NativeTranscript.Transcript) = parent := by
    cases parent
    simp_all
  have exactKey : (NativeBabyBearBatchRandomLaw.phase g parent).pending.input =
      TranscriptFrame.encodeMany (before ++ randomFrames g) := by
    rw [receiptPhase_input, encoded, SingleOpeningExposure.encodeMany_append]
  simp only [decodeReceiptQuote, parsed, Option.bind_eq_bind, Option.bind_some, TranscriptFrame.decodeAll_encodeMany _ valid,
    strip, restored, exactKey]
  split
  · rfl
  · rename_i rejected
    exact False.elim (rejected ⟨by simpa only [strip, restored] using exactKey, valid⟩)

/-- Decode the candidate directly from the first read selected by the machine. -/
noncomputable def selectDecodedReceiptQuote {S A : Type} (step : S → OracleMachine.Command S A)
    (g : NativeBrakedownParameters.Geometry) (profile : Digest) (enough : 9 ≤ g.randomCount.val)
    (packet : (S ⊕ A) × List Observation) : Option ReceiptQuote :=
  selectReceiptQuote step (fun old =>
    (CausalStreamExposure.firstRead step old).bind (decodeReceiptQuote g profile enough)) packet

theorem selectDecodedReceiptQuote_native {S A : Type} (step : S → OracleMachine.Command S A)
    (packet : (S ⊕ A) × List Observation)
    (g : NativeBrakedownParameters.Geometry) (enough : 9 ≤ g.randomCount.val)
    (parent : NativeTranscript.Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (receipt input : Input) (first : CausalStreamExposure.firstRead step packet = some input)
    (parsed : fieldReceiptQuote input = some (TranscriptFrame.encodeMany (before ++ randomFrames g), receipt))
    (valid : ∀ entry ∈ before ++ randomFrames g, TranscriptFrame.Valid entry) :
    selectDecodedReceiptQuote step g parent.profile enough packet =
      some ⟨g, parent, before ++ randomFrames g, NativeTranscript.utf8 "mw batch random linear test", by
        change (NativeBabyBearBatchRandomLaw.phase g parent).pending.input = _
        rw [receiptPhase_input, encoded, SingleOpeningExposure.encodeMany_append], valid, enough, receipt⟩ := by
  have exactKey : (NativeBabyBearBatchRandomLaw.phase g parent).pending.input =
      TranscriptFrame.encodeMany (before ++ randomFrames g) := by
    rw [receiptPhase_input, encoded, SingleOpeningExposure.encodeMany_append]
  apply selectReceiptQuote_of_actual step _ packet _ input first
  · rw [first, Option.bind_some, decodeReceiptQuote_native g enough parent before encoded receipt input parsed valid]
  · exact parsed.trans (congrArg (fun key => some (key, receipt)) exactKey.symm)

/-- The receipt collector uses only the sample count from batch geometry. -/
def receiptGeometry (count : NativeUsizeMessage.Usize) : NativeBrakedownParameters.Geometry :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, count⟩

/-- Interpret the count quoted in the exact field frame. The subsequent
fixed-count decoder checks the modulus, frame labels and reconstructed key. -/
noncomputable def decodeAnyReceiptQuote (profile : Digest) (input : Input) : Option ReceiptQuote := by
  classical
  exact do
    let (fieldKey, _) ← fieldReceiptQuote input
    let frames ← TranscriptFrame.decodeAll fieldKey
    let field ← frames.reverse.head?
    let count ← NativeIndexInputView.readU64 (field.message.drop 16)
    if enough : 9 ≤ count.val then decodeReceiptQuote (receiptGeometry count) profile enough input else none

theorem decodeAnyReceiptQuote_native (g : NativeBrakedownParameters.Geometry) (enough : 9 ≤ g.randomCount.val)
    (parent : NativeTranscript.Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (receipt input : Input)
    (parsed : fieldReceiptQuote input = some (TranscriptFrame.encodeMany (before ++ randomFrames g), receipt))
    (valid : ∀ entry ∈ before ++ randomFrames g, TranscriptFrame.Valid entry) :
    decodeAnyReceiptQuote parent.profile input =
      some ⟨receiptGeometry g.randomCount, parent, before ++ randomFrames g, NativeTranscript.utf8 "mw batch random linear test", by
        change (NativeBabyBearBatchRandomLaw.phase g parent).pending.input = _
        rw [receiptPhase_input, encoded, SingleOpeningExposure.encodeMany_append], valid, enough, receipt⟩ := by
  have head : (before ++ randomFrames g).reverse.head? = some
      ⟨4, NativeTranscript.utf8 "mw batch random linear test",
        TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
          TranscriptFrame.littleEndian 8 g.randomCount.val⟩ := by
    simp [randomFrames, List.reverse_append]
  have tail : (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
      TranscriptFrame.littleEndian 8 g.randomCount.val).drop 16 = TranscriptFrame.littleEndian 8 g.randomCount.val := by
    simpa only [TranscriptFrame.littleEndian_length] using
      (List.drop_left (l₁ := TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus)
        (l₂ := TranscriptFrame.littleEndian 8 g.randomCount.val))
  have fixed := decodeReceiptQuote_native (receiptGeometry g.randomCount) enough
    parent before encoded receipt input parsed valid
  simp only [decodeAnyReceiptQuote, parsed, Option.bind_eq_bind, Option.bind_some,
    TranscriptFrame.decodeAll_encodeMany _ valid, head, tail, NativeIndexInputView.readU64_encode,
    enough, dite_true, fixed]
  rfl

noncomputable def selectAnyReceiptQuote {S A : Type} (step : S → OracleMachine.Command S A)
    (profile : Digest) (packet : (S ⊕ A) × List Observation) : Option ReceiptQuote :=
  selectReceiptQuote step (fun old =>
    (CausalStreamExposure.firstRead step old).bind (decodeAnyReceiptQuote profile)) packet

/-- An actual finished native batch supplies the decoded early-receipt
event whenever its first index read precedes all reads of its field key. -/
theorem decodedReceiptEvent_of_finished_random {S A : Type}
    (step : S → OracleMachine.Command S A) (packet : (S ⊕ A) × List Observation)
    (g : NativeBrakedownParameters.Geometry) (enough : 9 ≤ g.randomCount.val) (fuel : ℕ)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims)
    (parent : NativeTranscript.Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (raw : RawBatchResponses) (domain count : NativeUsizeMessage.Usize)
    (world : World) (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (finished : (run (NativeBabyBearColumnChecks.batchRandom g fuel
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)) world).run.1 = .finished state next)
    (first : CausalStreamExposure.firstRead step packet =
      some (NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label domain count))
    (unseen : CausalStreamExposure.seen packet.2
      (NativeBabyBearBatchRandomLaw.phase g (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input = false)
    (valid : ∀ entry ∈ (before ++ frame context root queries claims :: randomFrames g) ++
      indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1 raw domain count, TranscriptFrame.Valid entry) :
    receiptQuoteEvent (selectAnyReceiptQuote step parent.profile) packet world := by
  let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
  let parentFrames := before ++ [frame context root queries claims]
  let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
  have encodedBound : bound.input = TranscriptFrame.encodeMany parentFrames := by
    change parent.input ++ TranscriptFrame.encode (frame context root queries claims) = _
    rw [encoded, SingleOpeningExposure.encodeMany_append]
    simp [TranscriptFrame.encodeMany]
  have framesEq : parentFrames ++ randomFrames g = before ++ frame context root queries claims :: randomFrames g := by
    simp [parentFrames, List.append_assoc]
  have validField : ∀ entry ∈ parentFrames ++ randomFrames g, TranscriptFrame.Valid entry := by
    intro entry member
    rw [framesEq] at member
    exact valid entry (List.mem_append_left _ member)
  have parsed := fieldReceiptQuote_actual g fuel context root queries claims parent before encoded
    raw domain count world state next finished valid
  rw [random_input g context root queries claims parent before encoded, ← framesEq] at parsed
  have decoded := decodeAnyReceiptQuote_native g enough bound parentFrames encodedBound receipt _ parsed validField
  have selected := selectReceiptQuote_of_actual step
    (fun old => (CausalStreamExposure.firstRead step old).bind (decodeAnyReceiptQuote bound.profile))
    packet _ _ first (by rw [first, Option.bind_some, decoded]) (by
      change fieldReceiptQuote _ = some ((NativeBabyBearBatchRandomLaw.phase g bound).pending.input, receipt)
      rw [receiptPhase_input, encodedBound, ← SingleOpeningExposure.encodeMany_append]
      exact parsed)
  change receiptQuoteEvent (selectAnyReceiptQuote step bound.profile) packet world
  rw [receiptQuoteEvent, selectAnyReceiptQuote, selected]
  exact ⟨unseen, fuel, state, next, finished, rfl⟩

/-- A completed positive-count batch begins with a positive field read at
offset zero, even when the first candidate is rejected. -/
theorem finished_random_first_output_at_label (g : NativeBrakedownParameters.Geometry) (fuel : ℕ)
    (parent : NativeTranscript.Transcript) (label : Input) (world : World)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (positive : 0 < g.randomCount.val)
    (finished : (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) world).run.1 = .finished state next) :
    let key := (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount).pending.input
    ∃ later, (run (NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector label g.randomCount) world).run.2 =
      .start key :: .output key 0 (InputIndexedOracle.bytes world key 0 4) :: later := by
  let phase := NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector label g.randomCount
  change (run (NativeFieldVector.request NativeFields.babyBearModulus fuel (NativePrimeRequest.prepare parent .vector)
    label g.randomCount.val) world).run.1 = _ at finished
  change ∃ later, (run (NativeFieldVector.request NativeFields.babyBearModulus fuel (NativePrimeRequest.prepare parent .vector)
    label g.randomCount.val) world).run.2 =
    .start phase.pending.input :: .output phase.pending.input 0 (InputIndexedOracle.bytes world phase.pending.input 0 4) :: later
  cases fuel with
  | zero =>
    rw [NativeFieldVector.run_request] at finished
    change (NativeFieldVector.finishExecute world (NativeFieldVector.initial phase g.randomCount.val)).1 = _ at finished
    simp [NativeFieldVector.finishExecute, NativeFieldVector.initial, Nat.ne_of_gt positive] at finished
  | succ fuel =>
    rw [NativeFieldVector.run_request]
    let initial := NativeFieldVector.initial phase g.randomCount.val
    change ∃ later, [.start phase.pending.input] ++
      ((NativeFieldVector.execute NativeFields.babyBearModulus (fuel + 1) initial world).2 ++
        (NativeFieldVector.finishExecute world
          (NativeFieldVector.execute NativeFields.babyBearModulus (fuel + 1) initial world).1).2) =
      .start phase.pending.input :: .output phase.pending.input 0 (InputIndexedOracle.bytes world phase.pending.input 0 4) :: later
    have nonzero : initial.remaining ≠ 0 := Nat.ne_of_gt positive
    simp only [NativeFieldVector.execute, nonzero, ite_false, NativeFieldObservationScope.trial_log,
      show CanonicalByteSampler.byteCount NativeFields.babyBearModulus = 4 by decide +kernel,
      List.singleton_append]
    exact ⟨_, rfl⟩

theorem finished_batchRandom_first_output (g : NativeBrakedownParameters.Geometry) (fuel : ℕ)
    (parent : NativeTranscript.Transcript) (world : World)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (positive : 0 < g.randomCount.val)
    (finished : (run (NativeBabyBearColumnChecks.batchRandom g fuel parent) world).run.1 = .finished state next) :
    let key := (NativeBabyBearBatchRandomLaw.phase g parent).pending.input
    ∃ later, (run (NativeBabyBearColumnChecks.batchRandom g fuel parent) world).run.2 =
      .start key :: .output key 0 (InputIndexedOracle.bytes world key 0 4) :: later :=
  finished_random_first_output_at_label g fuel parent
    (NativeTranscript.utf8 "mw batch random linear test") world state next positive finished

/-- Recover the native collector and causally first index read from the
accepted parameterized verifier and its subtrace in an enclosing program. -/
theorem firstIndex_of_verifyFromParameters {A : Type}
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (program : Program A) (world : World)
    (accepted : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel
      queries claims raw parent root columns) world).run.1 = true)
    (included : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel
      queries claims raw parent root columns) world).run.2.Sublist (run program world).run.2) :
    ∃ g, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      ∃ state next,
        (run (NativeBabyBearColumnChecks.batchRandom g fuel (NativeBabyBearColumnChecks.bindBatchQueries
          parent (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims)) world).run.1 =
          .finished state next ∧
        (let key := (NativeBabyBearBatchRandomLaw.phase g (NativeBabyBearColumnChecks.bindBatchQueries
          parent (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims)).pending.input
         ∃ later, (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.2 =
           .hash (NativeBabyBearColumnChecks.contextInput parameters)
             (List.ofFn (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters))) ::
           .start key :: .output key 0 (InputIndexedOracle.bytes world key 0 4) :: later) ∧
        Nonempty (ProgramFirstStreamRead.First program world
          (NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label
            parameters.code.blocks parameters.queries)) := by
  obtain ⟨_, g, built, acceptedClaims, claimsLog⟩ :=
    NativeBabyBearColumnChecks.verifyFromParameters_origin parameters fuel queries claims raw parent root columns world accepted
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  let claimProgram := NativeBabyBearColumnChecks.verifyBatchClaims g parameters.width.val parameters.numVariables.val
    parameters.code.messageBlocks.val parameters.leftVariables.val fuel queries claims raw parent context root
    parameters.code.blocks parameters.queries columns
  let boundProgram := NativeBabyBearColumnChecks.verifyBoundBatch g parameters.width.val parameters.numVariables.val
    parameters.code.messageBlocks.val parameters.leftVariables.val fuel queries claims raw parent context root
    parameters.code.blocks parameters.queries columns
  change (run claimProgram world).run.1 = true at acceptedClaims
  obtain ⟨claimQueries, interpreted, acceptedBound, _⟩ := NativeBabyBearColumnChecks.verifyBatchClaims_origin
    g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val parameters.leftVariables.val
    fuel queries claims raw parent context root parameters.code.blocks parameters.queries columns world acceptedClaims
  change (run boundProgram world).run.1 = true at acceptedBound
  have boundLog : (run claimProgram world).run.2 = (run boundProgram world).run.2 := by
    simp only [claimProgram, NativeBabyBearColumnChecks.verifyBatchClaims, interpreted, OracleProgram.run_bind,
      ObservationReplay.run_bind, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil, boundProgram]
  obtain ⟨checked, state, next, checkedQueries, finished, _, acceptedBatch⟩ :=
    NativeBabyBearColumnChecks.verifyBoundBatch_origin g parameters.width.val parameters.numVariables.val
      parameters.code.messageBlocks.val parameters.leftVariables.val fuel queries claims raw parent context root
      parameters.code.blocks parameters.queries columns world acceptedBound
  let random := state.values.map fun (value : ℕ) =>
    NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
  let batchProgram := verifyBatch g parameters.code.messageBlocks.val parameters.leftVariables.val checked random
    raw next parameters.code.blocks parameters.queries root columns
  let collector := NativeBabyBearColumnChecks.batchRandom g fuel
    (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)
  have batchLog : (run boundProgram world).run.2 = (run collector world).run.2 ++ (run batchProgram world).run.2 := by
    by_cases bad : parameters.leftVariables.val > parameters.numVariables.val ∨
        g.randomCount.val ≠ parameters.width.val * g.rows
    · simp only [boundProgram, NativeBabyBearColumnChecks.verifyBoundBatch, ite_eq_left bad, OracleProgram.run,
        CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at acceptedBound
    · simp only [boundProgram, NativeBabyBearColumnChecks.verifyBoundBatch, ite_eq_right bad, checkedQueries,
        OracleProgram.run_bind, ObservationReplay.run_bind, finished]
      rfl
  have claimIncluded : (run claimProgram world).run.2.Sublist (run program world).run.2 := by
    rw [claimsLog] at included
    exact (List.sublist_cons_self _ _).trans included
  have specs := NativeBrakedownParameters.build_spec NativeGoldBlockCode.description parameters g built
  have positive := specs.basic.2.2.2
  have samples : 0 < g.randomCount.val := by
    rw [specs.computed]
    change 0 < (2^parameters.leftVariables.val * parameters.width.val) * parameters.width.val
    have widthPositive := Nat.pos_of_ne_zero specs.basic.1
    positivity
  obtain ⟨tail, fieldLog⟩ := finished_batchRandom_first_output g fuel _ world state next samples finished
  change (run collector world).run.2 = _ at fieldLog
  refine ⟨g, built, state, next, finished, ?_, ?_⟩
  · dsimp only
    rw [claimsLog, boundLog, batchLog, fieldLog]
    exact ⟨_, rfl⟩
  apply NativeBabyBearColumnChecks.index_first_read_of_accepted g parameters.code.messageBlocks.val
    parameters.leftVariables.val checked random raw next parameters.code.blocks parameters.queries root columns
    program world (Nat.pos_of_ne_zero positive) acceptedBatch
  apply List.Sublist.trans _ (boundLog ▸ claimIncluded)
  rw [batchLog]
  exact List.sublist_append_right _ _

theorem receiptIndexFrames_valid (g : NativeBrakedownParameters.Geometry)
    (context root : Digest) (queries : BatchQueries) (claims : BatchClaims) (before : List TranscriptFrame.Frame)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (raw : RawBatchResponses)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (domain count : NativeUsizeMessage.Usize) (world : World) (consumed : Input) :
    ∀ entry ∈ (before ++ frame context root queries claims :: randomFrames g) ++
      indexSuffix (NativeTranscript.receipt world consumed).run.1 raw domain count, TranscriptFrame.Valid entry := by
  intro entry member
  rcases List.mem_append.mp member with field | suffix
  · rcases List.mem_append.mp field with prior | field
    · exact validBefore entry prior
    · simp only [randomFrames, List.mem_cons, List.not_mem_nil, or_false] at field
      rcases field with rfl | rfl | rfl | rfl
      · exact ⟨by change (NativeTranscript.utf8 "mw batched row-code v1").length < _; decide +kernel, batchFits⟩
      · unfold TranscriptFrame.Valid; decide +kernel
      · unfold TranscriptFrame.Valid; decide +kernel
      · refine ⟨by change (NativeTranscript.utf8 "mw batch random linear test").length < _; decide +kernel, ?_⟩
        change (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
          TranscriptFrame.littleEndian 8 g.randomCount.val).length < TranscriptFrame.lengthLimit
        rw [List.length_append, TranscriptFrame.littleEndian_length, TranscriptFrame.littleEndian_length]
        decide +kernel
  · simp only [indexSuffix, List.mem_cons, List.not_mem_nil, or_false] at suffix
    rcases suffix with rfl | rfl | rfl | rfl
    · refine ⟨by change (NativeTranscript.utf8 "mw batch random linear test").length < _; decide +kernel, ?_⟩
      change (NativeTranscript.receipt world consumed).run.1.length < TranscriptFrame.lengthLimit
      rw [NativeTranscript.receipt_length]
      decide +kernel
    · exact ⟨by change (NativeTranscript.utf8 "mw batch linear responses").length < _; decide +kernel, responseFits⟩
    · refine ⟨by change (NativeTranscript.utf8 "index domain").length < _; decide +kernel, ?_⟩
      change (TranscriptFrame.littleEndian 8 domain.val).length < TranscriptFrame.lengthLimit
      rw [TranscriptFrame.littleEndian_length]
      decide +kernel
    · refine ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel, ?_⟩
      change (TranscriptFrame.littleEndian 8 (count.val * 8)).length < TranscriptFrame.lengthLimit
      rw [TranscriptFrame.littleEndian_length]
      decide +kernel

/-- At the actual first index read of an accepted calibrated verifier call,
either its field key was already read or the decoded early-receipt event holds. -/
theorem verifyFromParameters_firstIndex_cases {A : Type}
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (role : NativeBrakedownCalibration.Role)
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (program : Program A) (world : World)
    (accepted : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel
      queries claims raw parent root columns) world).run.1 = true)
    (included : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel
      queries claims raw parent root columns) world).run.2.Sublist (run program world).run.2) :
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
    ∃ g state next, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      (run (NativeBabyBearColumnChecks.batchRandom g fuel bound) world).run.1 = .finished state next ∧
      ∃ first : ProgramFirstStreamRead.First program world
          (NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label
            parameters.code.blocks parameters.queries),
        let packet := (runPrefix first.position program world).run
        CausalStreamExposure.seen packet.2 (NativeBabyBearBatchRandomLaw.phase g bound).pending.input = true ∨
          receiptQuoteEvent (selectAnyReceiptQuote OracleProgramMachine.step parent.profile) packet world := by
  intro context bound
  obtain ⟨g, built, state, next, finished, _, ⟨first⟩⟩ := firstIndex_of_verifyFromParameters parameters fuel
    queries claims raw parent root columns program world accepted included
  refine ⟨g, state, next, built, finished, first, ?_⟩
  dsimp only
  cases seen : CausalStreamExposure.seen (runPrefix first.position program world).run.2
      (NativeBabyBearBatchRandomLaw.phase g bound).pending.input with
  | true => exact Or.inl rfl
  | false =>
    exact Or.inr (decodedReceiptEvent_of_finished_random OracleProgramMachine.step _ g
      (NativeBabyBearBatchRandomLaw.role_receipt_samples NativeGoldBlockCode.description parameters g built role width)
      fuel context root queries claims parent before encoded raw parameters.code.blocks parameters.queries
      world state next finished first.selected seen
      (receiptIndexFrames_valid g context root queries claims before validBefore (batchFits context) raw responseFits
        parameters.code.blocks parameters.queries world state.phase.consumed))

/-- A first index read with an unseen field key must belong to the
attacker when the honest trace begins with its context hash and field read. -/
theorem early_index_in_attacker_log {A B : Type} (attacker : Program A) (verify : A → Program B)
    (world : World) (indexKey fieldKey contextBytes contextDigest : Input)
    (apart : indexKey ≠ fieldKey) (later : List Observation)
    (verifierLog : (run (verify (run attacker world).run.1) world).run.2 =
      .hash contextBytes contextDigest :: .start fieldKey ::
        .output fieldKey 0 (InputIndexedOracle.bytes world fieldKey 0 4) :: later)
    (first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world indexKey)
    (unseen : CausalStreamExposure.seen
      (runPrefix first.position (OracleProgram.bind attacker verify) world).run.2 fieldKey = false) :
    CausalStreamExposure.seen (run attacker world).run.2 indexKey = true := by
  let attackLog := (run attacker world).run.2
  let verifier := verify (run attacker world).run.1
  let log := (run (OracleProgram.bind attacker verify) world).run.2
  let entry := Observation.output indexKey first.offset (InputIndexedOracle.bytes world indexKey first.offset first.count)
  have composed : log = attackLog ++ (run verifier world).run.2 := by
    simp only [log, OracleProgram.run_bind, ObservationReplay.run_bind, attackLog, verifier]
  have outputAt : log[first.position]? = some entry := first.outputAt
  by_cases before : first.position < attackLog.length
  · rw [composed, List.getElem?_append_left before] at outputAt
    apply List.any_eq_true.mpr
    refine ⟨entry, List.mem_of_getElem? outputAt, ?_⟩
    simpa only [entry, CausalStreamExposure.touches, decide_eq_true_eq, true_and, InputIndexedOracle.bytes_length] using first.positive
  · rw [composed, List.getElem?_append_right (Nat.le_of_not_gt before), show (run verifier world).run.2 = _ from verifierLog] at outputAt
    have late : attackLog.length + 2 < first.position := by
      by_contra! small
      have options : first.position - attackLog.length = 0 ∨
          first.position - attackLog.length = 1 ∨ first.position - attackLog.length = 2 := by omega
      rcases options with zero | one | two
      · simp [zero, entry] at outputAt
      · simp [one, entry] at outputAt
      · simp [two, entry, apart.symm] at outputAt
    let field := Observation.output fieldKey 0 (InputIndexedOracle.bytes world fieldKey 0 4)
    have fieldAt : log[attackLog.length + 2]? = some field := by
      rw [composed, List.getElem?_append_right (by omega), show (run verifier world).run.2 = _ from verifierLog]
      simp [field]
    have inPrefix : ((runPrefix first.position (OracleProgram.bind attacker verify) world).run.2)[attackLog.length + 2]? =
        some field := by
      rw [first.history, List.getElem?_take_of_lt late]
      exact fieldAt
    have seen : CausalStreamExposure.seen
        (runPrefix first.position (OracleProgram.bind attacker verify) world).run.2 fieldKey = true := by
      apply List.any_eq_true.mpr
      refine ⟨field, List.mem_of_getElem? inPrefix, ?_⟩
      simp [field, CausalStreamExposure.touches, InputIndexedOracle.bytes_length]
    rw [unseen] at seen
    contradiction

/-- In an accepted native verifier call, the early-receipt branch comes
from a read in the preceding program. The call itself starts with a field read. -/
theorem verifyFromParameters_early_at_handoff {A : Type}
    (attacker : Program A) (verify : A → Program Bool) (world : World)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (role : NativeBrakedownCalibration.Role)
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (actual : verify (run attacker world).run.1 =
      NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
    (accepted : (run (OracleProgram.bind attacker verify) world).run.1 = true) :
    let composed := OracleProgram.bind attacker verify
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
    ∃ g state next, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      (run (NativeBabyBearColumnChecks.batchRandom g fuel bound) world).run.1 = .finished state next ∧
      let indexKey := NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label
        parameters.code.blocks parameters.queries
      ∃ first : ProgramFirstStreamRead.First composed world indexKey,
        let packet := (runPrefix first.position composed world).run
        CausalStreamExposure.seen packet.2 (NativeBabyBearBatchRandomLaw.phase g bound).pending.input = true ∨
          (CausalStreamExposure.seen (run attacker world).run.2 indexKey = true ∧
            receiptQuoteEvent (selectAnyReceiptQuote OracleProgramMachine.step parent.profile) packet world) := by
  intro composed context bound
  have callAccepted : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world).run.1 = true := by
    rwa [OracleProgram.run_bind, ObservationReplay.run_bind, actual] at accepted
  have included : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world).run.2.Sublist (run composed world).run.2 := by
    change List.Sublist _ (run (OracleProgram.bind attacker verify) world).run.2
    rw [OracleProgram.run_bind, ObservationReplay.run_bind, actual]
    exact List.sublist_append_right _ _
  obtain ⟨g, built, state, next, finished, ⟨later, log⟩, ⟨first⟩⟩ :=
    firstIndex_of_verifyFromParameters parameters fuel queries claims raw parent root columns composed world callAccepted included
  refine ⟨g, state, next, built, finished, first, ?_⟩
  let fieldKey := (NativeBabyBearBatchRandomLaw.phase g bound).pending.input
  let indexKey := NativePrequeryIndexLaw.requestInput (bindBatchResponses next raw) NativeGoldPcsColumns.label
    parameters.code.blocks parameters.queries
  let packet := (runPrefix first.position composed world).run
  change CausalStreamExposure.seen packet.2 fieldKey = true ∨ _
  cases seen : CausalStreamExposure.seen packet.2 fieldKey with
  | true => exact Or.inl rfl
  | false =>
    apply Or.inr
    have spelling := index_spelling_of_finished_random g fuel context root queries claims parent before encoded raw
      parameters.code.blocks parameters.queries world state next finished
    have apart : indexKey ≠ fieldKey := by
      change indexKey ≠ (NativeBabyBearBatchRandomLaw.phase g
        (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input
      change indexKey = _ at spelling
      rw [spelling, random_input g context root queries claims parent before encoded,
        SingleOpeningExposure.encodeMany_append]
      intro equal
      have lengths := congrArg List.length equal
      rw [List.length_append] at lengths
      have nonempty : 0 < (TranscriptFrame.encodeMany
          (indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1 raw
            parameters.code.blocks parameters.queries)).length := by
        simp [indexSuffix, TranscriptFrame.encodeMany, TranscriptFrame.encode]
      omega
    exact ⟨early_index_in_attacker_log attacker verify world indexKey fieldKey _ _ apart later
      (actual ▸ log) first seen,
      decodedReceiptEvent_of_finished_random OracleProgramMachine.step packet g
        (NativeBabyBearBatchRandomLaw.role_receipt_samples NativeGoldBlockCode.description parameters g built role width)
        fuel context root queries claims parent before encoded raw parameters.code.blocks parameters.queries
        world state next finished first.selected seen
        (receiptIndexFrames_valid g context root queries claims before validBefore (batchFits context) raw responseFits
          parameters.code.blocks parameters.queries world state.phase.consumed)⟩

/-- A key already seen at a first-read cut has an actual earlier first read. -/
theorem earlier_firstRead {A : Type} (program : Program A) (world : World) (fieldKey indexKey : Input)
    (index : ProgramFirstStreamRead.First program world indexKey)
    (seen : CausalStreamExposure.seen (runPrefix index.position program world).run.2 fieldKey = true) :
    ∃ field : ProgramFirstStreamRead.First program world fieldKey, field.position < index.position := by
  obtain ⟨entry, member, positive⟩ := List.any_eq_true.mp seen
  rw [index.history] at member
  have full : CausalStreamExposure.seen (run program world).run.2 fieldKey = true :=
    List.any_eq_true.mpr ⟨entry, List.mem_of_mem_take member, positive⟩
  obtain ⟨field⟩ := ProgramFirstStreamRead.recover program world fieldKey full
  refine ⟨field, ?_⟩
  by_contra! late
  have inside : entry ∈ (runPrefix field.position program world).run.2 := by
    rw [field.history]
    exact List.Sublist.subset (List.take_sublist_take_left late) member
  have impossible := List.any_eq_false.mp field.fresh entry inside
  rw [positive] at impossible
  contradiction

/-- The checkpoint chosen from the field-read packet alone. -/
noncomputable def fieldReadLog (dummy context root : Digest) (history : List Observation)
    (key : Input) (mentioned : (context, root) ∈ NativeParentLedger.direct key) :
    MerkleTreeExtractor.QueryLog Input Digest :=
  Classical.choose (NativeRootFamilyHistory.checkpoint_at_positive_read
    NativeBabyBearColumnAuthentication.encoding dummy history key (context, root) mentioned)

theorem fieldReadLog_recorded (dummy context root : Digest) (history : List Observation)
    (key : Input) (mentioned : (context, root) ∈ NativeParentLedger.direct key)
    (offset : ℕ) (values : Input) (positive : values ≠ []) (after : List Observation)
    (height : NativeMerkleShapeFamily.Height) :
    ⟨(context, height), ⟨root, fieldReadLog dummy context root history key mentioned⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (history ++ .output key offset values :: after)).2.checkpoints.checkpoints :=
  Classical.choose_spec (NativeRootFamilyHistory.checkpoint_at_positive_read
    NativeBabyBearColumnAuthentication.encoding dummy history key (context, root) mentioned)
    offset values positive after height

/-- On the earlier-field branch the root checkpoint is already fixed at
the field first-read packet, and is also available at the actual index cut. -/
theorem earlier_field_checkpoint_of_mentioned {A : Type} (program : Program A) (world : World)
    (dummy context root : Digest) (fieldKey indexKey : Input)
    (mentioned : (context, root) ∈ NativeParentLedger.direct fieldKey)
    (index : ProgramFirstStreamRead.First program world indexKey)
    (seen : CausalStreamExposure.seen (runPrefix index.position program world).run.2 fieldKey = true) :
    ∃ field : ProgramFirstStreamRead.First program world fieldKey, field.position < index.position ∧
        let log := fieldReadLog dummy context root (runPrefix field.position program world).run.2 fieldKey mentioned
        (∀ height : NativeMerkleShapeFamily.Height,
          ⟨(context, height), ⟨root, log⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (runPrefix index.position program world).run.2).2.checkpoints.checkpoints) ∧
        ∀ other : World, (runPrefix field.position program other).run = (runPrefix field.position program world).run →
          ∀ height : NativeMerkleShapeFamily.Height, ⟨(context, height), ⟨root, log⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (run program other).run.2).2.checkpoints.checkpoints := by
  obtain ⟨field, earlier⟩ := earlier_firstRead program world fieldKey indexKey index seen
  let prior := (runPrefix field.position program world).run.2
  have stable := fieldReadLog_recorded dummy context root prior fieldKey mentioned
  refine ⟨field, earlier, ?_, ?_⟩
  · intro height
    let history := (runPrefix index.position program world).run.2
    let values := InputIndexedOracle.bytes world fieldKey field.offset field.count
    have atField : history[field.position]? = some (.output fieldKey field.offset values) := by
      change (runPrefix index.position program world).run.2[field.position]? = _
      rw [index.history, List.getElem?_take_of_lt earlier]
      exact field.outputAt
    have inside := (List.getElem?_eq_some_iff.mp atField).1
    have entry := (List.getElem?_eq_some_iff.mp atField).2
    have split := List.take_append_drop field.position history
    have initial : history.take field.position = prior := by
      change ((runPrefix index.position program world).run.2.take field.position) = _
      rw [index.history, List.take_take, Nat.min_eq_left earlier.le, ← field.history]
    rw [initial, List.drop_eq_getElem_cons inside, entry] at split
    have nonempty : values ≠ [] := by
      apply List.ne_nil_of_length_pos
      simpa only [values, InputIndexedOracle.bytes_length] using field.positive
    have recorded := stable field.offset values nonempty (history.drop (field.position + 1)) height
    rw [split] at recorded
    exact recorded
  · intro other equal height
    have selected : CausalStreamExposure.firstRead OracleProgramMachine.step
        (runPrefix field.position program other).run = some fieldKey := by
      rw [equal]
      exact field.selected
    obtain ⟨read, position⟩ := ProgramStreamReadCoverage.first program other field.position fieldKey selected
    let history := (run program other).run.2
    have inside : read.position < history.length := (List.getElem?_eq_some_iff.mp read.outputAt).1
    have entry := (List.getElem?_eq_some_iff.mp read.outputAt).2
    have split := List.take_append_drop read.position history
    rw [List.drop_eq_getElem_cons inside, entry, ← read.history, position, congrArg Prod.snd equal] at split
    have nonempty : InputIndexedOracle.bytes other fieldKey read.offset read.count ≠ [] := by
      apply List.ne_nil_of_length_pos
      simpa only [InputIndexedOracle.bytes_length] using read.positive
    have recorded := stable read.offset _ nonempty (history.drop (field.position + 1)) height
    rw [split] at recorded
    exact recorded

theorem earlier_field_checkpoint {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) (dummy context root : Digest)
    (queries : BatchQueries) (claims : BatchClaims) (parent : NativeTranscript.Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ entry ∈ before ++ frame context root queries claims :: randomFrames g, TranscriptFrame.Valid entry)
    (indexKey : Input) (index : ProgramFirstStreamRead.First program world indexKey)
    (seen : CausalStreamExposure.seen (runPrefix index.position program world).run.2
      (NativeBabyBearBatchRandomLaw.phase g
        (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input = true) :
    let fieldKey := (NativeBabyBearBatchRandomLaw.phase g
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input
    ∃ field : ProgramFirstStreamRead.First program world fieldKey, field.position < index.position ∧
      ∃ mentioned : (context, root) ∈ NativeParentLedger.direct fieldKey,
        let log := fieldReadLog dummy context root (runPrefix field.position program world).run.2 fieldKey mentioned
        (∀ height : NativeMerkleShapeFamily.Height,
          ⟨(context, height), ⟨root, log⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (runPrefix index.position program world).run.2).2.checkpoints.checkpoints) ∧
        ∀ other : World, (runPrefix field.position program other).run = (runPrefix field.position program world).run →
          ∀ height : NativeMerkleShapeFamily.Height, ⟨(context, height), ⟨root, log⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (run program other).run.2).2.checkpoints.checkpoints := by
  intro fieldKey
  have mentioned : (context, root) ∈ NativeParentLedger.direct fieldKey := by
    change (context, root) ∈ NativeParentLedger.direct (NativeBabyBearBatchRandomLaw.phase g
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input
    rw [random_input g context root queries claims parent before encoded]
    exact mentions context root queries claims before (randomFrames g) valid
  obtain ⟨field, earlier, checkpoint, retained⟩ :=
    earlier_field_checkpoint_of_mentioned program world dummy context root fieldKey indexKey mentioned index seen
  exact ⟨field, earlier, mentioned, checkpoint, retained⟩

/-- At the earlier field read, one fixed checkpoint supplies the source
word for the calibrated rectangular proximity law. The bound includes
every possible completion fuel of the native field request. -/
theorem earlier_field_proximity_probability_at_phase {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (role : NativeBrakedownCalibration.Role)
    (height : g.height = NativeBrakedownCalibration.height .babyBear role)
    (supported : g.height ≤ 26)
    (dummy context root : Digest) (phase : NativeTranscript.FieldPhase)
    (mentioned : (context, root) ∈ NativeParentLedger.direct phase.pending.input)
    (indexKey : Input) (index : ProgramFirstStreamRead.First program world indexKey)
    (seen : CausalStreamExposure.seen (runPrefix index.position program world).run.2 phase.pending.input = true) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let coefficientBlocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    ∃ field : ProgramFirstStreamRead.First program world phase.pending.input, field.position < index.position ∧
      ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
        (∀ shapeHeight : NativeMerkleShapeFamily.Height,
          ⟨(context, shapeHeight), ⟨root, log⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (runPrefix index.position program world).run.2).2.checkpoints.checkpoints) ∧
        let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
        (¬ ∃ source, CommonSource.RowsIn code source ∧ hammingDist word source ≤ radius) →
        (law[|{other | (runPrefix field.position program other).run = (runPrefix field.position program world).run}])
          {other | ∃ fuel, (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel width g.rows phase other).elim False
            (fun matrix => ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane) word)
              (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → NativeFields.BabyBear)) ≤ radius)} ≤
          1 / (2 : ENNReal)^137 := by
  intro width coefficientBlocks radius domain code
  obtain ⟨field, earlier, checkpoint, _⟩ :=
    earlier_field_checkpoint_of_mentioned program world dummy context root phase.pending.input indexKey mentioned index seen
  let log := fieldReadLog dummy context root (runPrefix field.position program world).run.2 phase.pending.input mentioned
  refine ⟨field, earlier, log, checkpoint, ?_⟩
  intro word far
  have positive : 0 < coefficientBlocks := by
    change 0 < NativeBrakedownCalibration.message .babyBear role
    cases role <;> decide +kernel
  have restrictions := NativeBrakedownCalibration.radius_valid .babyBear role
  have large : radius < NativeFields.babyBearModulus := restrictions.1
  have small : 3 * radius < 2 ^ g.height - coefficientBlocks + 1 := by
    rw [height]
    exact restrictions.2
  let initial := { CheckpointExecution.empty NativeMerkleShapeFamily.shape with
    hash := JointHashCache.project (runPrefix field.position program world).run.2 }
  have probability := NativeBabyBearBatchRandomLaw.eventual_rectangular_far_source_probability_at_phase
    OracleProgramMachine.step (OracleProgram.prefix_replay field.position program) world
    g width coefficientBlocks radius supported positive large small phase dummy root log
    NativeMerkleShapeFamily.shape initial rfl field.selected far
  refine probability.trans ?_
  rw [height]
  exact NativeBabyBearBatchRandomLaw.rectangular_role_rate_le role

theorem earlier_field_proximity_probability {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (role : NativeBrakedownCalibration.Role)
    (height : g.height = NativeBrakedownCalibration.height .babyBear role)
    (supported : g.height ≤ 26)
    (dummy context root : Digest) (queries : BatchQueries) (claims : BatchClaims) (parent : NativeTranscript.Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ entry ∈ before ++ frame context root queries claims :: randomFrames g, TranscriptFrame.Valid entry)
    (indexKey : Input) (index : ProgramFirstStreamRead.First program world indexKey)
    (seen : CausalStreamExposure.seen (runPrefix index.position program world).run.2
      (NativeBabyBearBatchRandomLaw.phase g
        (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input = true) :
    let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
    let phase := NativeBabyBearBatchRandomLaw.phase g bound
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let coefficientBlocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    ∃ field : ProgramFirstStreamRead.First program world phase.pending.input, field.position < index.position ∧
      ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
        (∀ shapeHeight : NativeMerkleShapeFamily.Height,
          ⟨(context, shapeHeight), ⟨root, log⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (runPrefix index.position program world).run.2).2.checkpoints.checkpoints) ∧
        let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
        (¬ ∃ source, CommonSource.RowsIn code source ∧ hammingDist word source ≤ radius) →
        (law[|{other | (runPrefix field.position program other).run = (runPrefix field.position program world).run}])
          {other | ∃ fuel, (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel width g.rows phase other).elim False
            (fun matrix => ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane) word)
              (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → NativeFields.BabyBear)) ≤ radius)} ≤
          1 / (2 : ENNReal)^137 := by
  intro bound phase
  have mentioned : (context, root) ∈ NativeParentLedger.direct phase.pending.input := by
    change (context, root) ∈ NativeParentLedger.direct (NativeBabyBearBatchRandomLaw.phase g
      (NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims)).pending.input
    rw [random_input g context root queries claims parent before encoded]
    exact mentions context root queries claims before (randomFrames g) valid
  exact earlier_field_proximity_probability_at_phase program world g role height supported dummy context root
    phase mentioned indexKey index seen

/-- Convert lifetime receipt charges to expected work using a threshold only
in the probability argument. The underlying history sequence is unchanged. -/
theorem receiptQuote_lifetime_le_work {P : Type}
    (past : ℕ → World → NativeTranscript.Execution P)
    (replay : ∀ fuel, ObservationReplay.Replayable (past fuel))
    (select : P × List Observation → Option ReceiptQuote)
    (prefixWork tickCost : P → ℕ) (work : World → ENNReal)
    (workMeasurable : Measurable work) (threshold : ℕ) (positive : 0 < threshold)
    (prefix_le : ∀ fuel world, (prefixWork (past fuel world).run.1 : ENNReal) ≤ work world)
    (log_le : ∀ fuel world, (past fuel world).run.2.length ≤ prefixWork (past fuel world).run.1)
    (active : ∀ packet view, select packet = some view → 1 ≤ tickCost packet.1)
    (cost_le : ∀ world, (∑' fuel, (tickCost (past fuel world).run.1 : ENNReal)) ≤ work world) :
    law {world | ∃ fuel, receiptQuoteEvent select (past fuel world).run world} ≤
      (1 / (threshold : ENNReal) + receiptQuoteRate threshold) * ∫⁻ world, work world ∂law := by
  let low (packet : P × List Observation) :=
    if prefixWork packet.1 < threshold then select packet else none
  have cover :
      {world | ∃ fuel, receiptQuoteEvent select (past fuel world).run world} ⊆
      {world | (threshold : ENNReal) ≤ work world} ∪
      {world | ∃ fuel, receiptQuoteEvent low (past fuel world).run world} := by
    rintro world ⟨fuel, found⟩
    by_cases small : prefixWork (past fuel world).run.1 < threshold
    · exact Or.inr ⟨fuel, by simpa only [receiptQuoteEvent, low, small, ite_true] using found⟩
    · exact Or.inl ((Nat.cast_le.mpr (Nat.le_of_not_gt small)).trans (prefix_le fuel world))
  have localCharge (fuel : ℕ) (world : World) :
      receiptQuoteCharge low (past fuel world).run ≤
        receiptQuoteRate threshold * (tickCost (past fuel world).run.1 : ENNReal) := by
    let packet := (past fuel world).run
    change receiptQuoteCharge low packet ≤ receiptQuoteRate threshold * (tickCost packet.1 : ENNReal)
    by_cases small : prefixWork packet.1 < threshold
    · cases chosen : select packet with
      | none => simp [receiptQuoteCharge, low, small, chosen]
      | some view =>
        by_cases ready : view.ready packet.2
        · have count : (NativeReceiptPrefixView.guesses 36 packet.2).card ≤ threshold :=
            ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _)).trans
              ((log_le fuel world).trans small.le)
          have tick : (1 : ENNReal) ≤ (tickCost packet.1 : ENNReal) := by
            exact_mod_cast active packet view chosen
          simp only [receiptQuoteCharge, low, small, ite_true, chosen, ready]
          calc
            _ ≤ receiptQuoteRate threshold :=
              add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr count) _) le_rfl
            _ = receiptQuoteRate threshold * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul' le_rfl tick
        · simp [receiptQuoteCharge, low, small, chosen, ready]
    · simp [receiptQuoteCharge, low, small]
  have lowBound := receiptQuote_lifetime_le past replay low
  have highBound := meas_ge_le_lintegral_div (μ := law) workMeasurable.aemeasurable
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive) : (threshold : ENNReal) ≠ 0) (ENNReal.natCast_ne_top threshold)
  apply (measure_mono cover).trans
  apply (measure_union_le _ _).trans
  calc
    _ ≤ (∫⁻ world, work world ∂law) / (threshold : ENNReal) +
        ∫⁻ world, (∑' fuel, receiptQuoteCharge low (past fuel world).run) ∂law := add_le_add highBound lowBound
    _ ≤ (∫⁻ world, work world ∂law) / (threshold : ENNReal) +
        ∫⁻ world, receiptQuoteRate threshold * work world ∂law := by
      apply add_le_add le_rfl
      apply lintegral_mono
      intro world
      calc
        _ ≤ ∑' fuel, receiptQuoteRate threshold * (tickCost (past fuel world).run.1 : ENNReal) :=
          ENNReal.tsum_le_tsum (fun fuel => localCharge fuel world)
        _ = _ := ENNReal.tsum_mul_left
        _ ≤ _ := mul_le_mul' le_rfl (cost_le world)
    _ = _ := by
      rw [lintegral_const_mul _ workMeasurable, add_mul, one_div, div_eq_mul_inv,
        mul_comm (∫⁻ world, work world ∂law)]

theorem receiptQuoteRate_at_144 :
    1 / ((2^144 : ℕ) : ENNReal) + receiptQuoteRate (2^144) ≤ 1 / (2 : ENNReal)^142 := by
  have bound : (1 : NNReal) / 2^144 + (2^144 / 256^36 + 1 / 2^512) ≤ 1 / 2^142 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [show (2 : ℝ)^512 = ((2 : ℝ)^128)^4 by rw [← pow_mul]]
    norm_num
  have two : (2 : NNReal) ≠ 0 := by norm_num
  have byte : (256 : NNReal) ≠ 0 := by norm_num
  have cast := ENNReal.coe_le_coe.mpr bound
  simp only [ENNReal.coe_add, ENNReal.coe_div (pow_ne_zero 144 two),
    ENNReal.coe_div (pow_ne_zero 36 byte), ENNReal.coe_div (pow_ne_zero 512 two),
    ENNReal.coe_div (pow_ne_zero 142 two), ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat] at cast
  simpa only [receiptQuoteRate, Nat.cast_pow, Nat.cast_ofNat] using cast

end FormalProof4FHE.HasteBoots.NativeBabyBearBatchRoot
