module
public import FormalProof4FHE.HasteBoots.NativeFinalPairedAvailability
@[expose] public section

/-! A structured response fixed by the column key can be checked against
a reference with eight nonfitting recovered columns. The bound pays for
no choice of a codeword after observing the ordered column sample. -/
namespace FormalProof4FHE.HasteBoots.NativeFinalFixedResponse
open NativeFinalColumnOverlap (Draw)
open NativeFinalColumnOverlapLifetime (firstReadPacketTest nativeDraw)
open InputIndexedOracle (Input World law)
open NativeTranscript (Observation)
open OracleProgram (Program run runPrefix)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
noncomputable section
local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

abbrev Position := Fin 32

structure Lane (Symbol : Type) [DecidableEq Symbol] where
  code : Set (Position → Symbol)
  available : Finset Position
  fitting : Finset Position
  raw : Position → Symbol
  reference : Position → Symbol
  response : Position → Symbol

def Lane.Eligible {Symbol : Type} [DecidableEq Symbol] (lane : Lane Symbol) : Prop :=
  25 ≤ Code.minDist lane.code ∧ lane.reference ∈ lane.code ∧ lane.response ∈ lane.code ∧
    lane.reference ≠ lane.response ∧ (lane.available \ lane.fitting).card ≤ 8 ∧
    ∀ position ∈ lane.fitting, lane.raw position = lane.reference position

def Lane.accepts {Symbol : Type} [DecidableEq Symbol] (lane : Lane Symbol) (draw : Draw) : Prop :=
  (∀ index, draw index ∈ lane.available) ∧ ColumnOpening.Agrees lane.raw lane.response draw

def test {Symbol : Type} [DecidableEq Symbol] (candidate : Option (Lane Symbol)) (draw : Draw) : Prop :=
  candidate.elim False (fun lane => lane.Eligible ∧ lane.accepts draw)

theorem uniform_lane {Symbol : Type} [DecidableEq Symbol] (lane : Lane Symbol) (eligible : lane.Eligible) :
    Pr{let draw ← $ᵗ Draw}[lane.accepts draw] ≤ (1 : ENNReal)/2^139 := by
  obtain ⟨distance, reference, response, different, outside, fits⟩ := eligible
  apply (ColumnOpening.falseResponse_available_bound lane.code lane.available lane.fitting lane.raw lane.reference lane.response
    reference response different fits 128).trans
  rw [Fintype.card_fin]
  have allowed : (lane.available \ lane.fitting).card + (32 - Code.minDist lane.code) ≤ 15 := by omega
  calc
    _ ≤ ((15 : ENNReal)/32)^128 :=
      pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right (Nat.cast_le.mpr allowed) _) _
    _ ≤ _ := by
      have rate : ((15 : NNReal)/32)^128 ≤ (1 : NNReal)/2^139 := by
        rw [← NNReal.coe_le_coe]
        norm_num
      have cast := ENNReal.coe_le_coe.mpr rate
      simpa only [ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
        ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^139 ≠ 0)] using cast

theorem uniform_test {Symbol : Type} [DecidableEq Symbol] (candidate : Option (Lane Symbol)) :
    Pr{let draw ← $ᵗ Draw}[test candidate draw] ≤ (1 : ENNReal)/2^139 := by
  cases candidate with
  | none => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le.trans zero_le
  | some lane =>
    by_cases eligible : lane.Eligible
    · exact (prEvent_mono _ _ _ (fun _ (passes : test (some lane) _) => passes.2)).trans (uniform_lane lane eligible)
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ passes => eligible passes.1)).le.trans zero_le

/-- The reference, raw word and challenged response may vary with the
literal key and its prior history. All three are fixed on the read fiber. -/
theorem lifetime {A Symbol : Type} [DecidableEq Symbol] (program : Program A)
    (select : List Observation → Input → Option (Lane Symbol)) :
    law {world | ∃ position, firstReadPacketTest (fun packet key => test (select packet.2 key))
      (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^139) ∂law :=
  NativeFinalColumnOverlapLifetime.first_read_packet_test_lifetime program
    (fun packet key => test (select packet.2 key)) _ (fun _ _ => uniform_test _)

theorem at_read {A Symbol : Type} [DecidableEq Symbol] (program : Program A) (world : World)
    (select : List Observation → Input → Option (Lane Symbol))
    (key : Input) (first : ProgramFirstStreamRead.First program world key) (lane : Lane Symbol)
    (chosen : select (runPrefix first.position program world).run.2 key = some lane)
    (eligible : lane.Eligible) (accepts : lane.accepts (nativeDraw key world)) :
    firstReadPacketTest (fun packet key => test (select packet.2 key)) (runPrefix first.position program world).run world := by
  simp only [firstReadPacketTest, first.selected, Option.elim_some, test, chosen]
  exact ⟨eligible, accepts⟩

open NativeGoldPcsExecution (Context)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open SingleOpeningChallengeLink (View)
open NativeRootFamilySourceSelection (Log)
open SingleOpeningRectangularData (Row)

abbrev Symbol (ctx : Context) := Fin ctx.parameters.code.blockWidth.val → Goldilocks
abbrev Coefficients (ctx : Context) :=
  Row ctx → Fin ctx.parameters.code.messageBlocks.val → Symbol ctx

def domain32 (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) : Position ↪ Goldilocks :=
  (finCongr size.symm).toEmbedding.trans (GoldCommonSourceTable.domain ctx.parameters primitive)

def word (dummy : Digest) (ctx : Context) (decoded : View) (source : Log)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) : Position → Row ctx → Symbol ctx :=
  fun position => SingleOpeningConcreteColumnFamily.source dummy ctx decoded source ((finCongr size.symm) position)

def recovered (dummy : Digest) (decoded : View) (source : Log) : Finset Position :=
  NativeFinalSparseSource.known dummy decoded.field.data.context decoded.field.data.root source

def fitting (domain : Position ↪ Goldilocks) (available : Finset Position)
    {ctx : Context} (raw : Position → Row ctx → Symbol ctx) (reference : Coefficients ctx) : Finset Position :=
  available \ ResponseCoefficients.sourceDiscrepancies domain available raw reference

def nativeLane (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (decoded : View) (source : Log)
    (reference : Coefficients ctx) (lane : Fin ctx.parameters.width.val) : Lane (Symbol ctx) :=
  let domain := domain32 ctx primitive size
  let available := recovered dummy decoded source
  let raw := word dummy ctx decoded source size
  let weights := RectangularMatrixResponse.weights
    (SingleOpeningFixedResponseData.left ctx.parameters decoded.field.data.query) lane
  ⟨BlockCode.code domain ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val,
    available, fitting domain available raw reference,
    StructuredOpening.combine weights raw,
    BlockEncoder.encode domain (ResponseCoefficients.aggregate weights reference),
    BlockEncoder.encode domain (RowLayout.padded (m := ctx.parameters.code.messageBlocks.val)
      (SingleOpeningFixedResponseData.messages ctx decoded.column.opening lane))⟩

theorem native_eligible (dummy : Digest) (ctx : Context) [NeZero ctx.parameters.code.blockWidth.val]
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (decoded : View) (source : Log)
    (reference : Coefficients ctx) (lane : Fin ctx.parameters.width.val)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (near : (ResponseCoefficients.sourceDiscrepancies (domain32 ctx primitive size)
      (recovered dummy decoded source) (word dummy ctx decoded source size) reference).card ≤ 8)
    (different : (nativeLane dummy ctx primitive size decoded source reference lane).reference ≠
      (nativeLane dummy ctx primitive size decoded source reference lane).response) :
    (nativeLane dummy ctx primitive size decoded source reference lane).Eligible := by
  classical
  let domain := domain32 ctx primitive size
  let available := recovered dummy decoded source
  let raw := word dummy ctx decoded source size
  let bad := ResponseCoefficients.sourceDiscrepancies domain available raw reference
  have inBad (position : Position) : position ∈ bad ↔
      position ∈ available ∧ ∃ row, BlockEncoder.encode domain (reference row) position ≠ raw position row := by
    exact @Finset.mem_filter Position _ (fun _ => Classical.propDecidable _) available position
  have sub : bad ⊆ available := fun point member => ((inBad point).mp member).1
  have complement : available \ (available \ bad) = bad := by
    ext position
    by_cases member : position ∈ bad
    · simp [member, sub member]
    · simp [member]
  refine ⟨?_, BlockEncoder.encode_mem_code _ _, BlockEncoder.encode_mem_code _ _, different, ?_, ?_⟩
  · change 25 ≤ Code.minDist (BlockCode.code domain ctx.parameters.code.messageBlocks.val
        ctx.parameters.code.blockWidth.val : Set (Position → Symbol ctx))
    rw [BlockCode.minDist _ _ _ (by rw [messages]; decide), Fintype.card_fin, messages]
  · change (available \ (available \ bad)).card ≤ 8
    rw [complement]
    exact near
  · intro position member
    have present := (Finset.mem_sdiff.mp member).1
    have correct : ∀ row, raw position row = BlockEncoder.encode domain (reference row) position := by
      intro row
      by_contra mismatch
      apply (Finset.mem_sdiff.mp member).2
      change position ∈ bad
      exact (inBad position).mpr ⟨present, row, Ne.symm mismatch⟩
    let weights := RectangularMatrixResponse.weights (SingleOpeningFixedResponseData.left ctx.parameters decoded.field.data.query) lane
    change StructuredOpening.combine weights raw position =
      BlockEncoder.encode domain (ResponseCoefficients.aggregate weights reference) position
    rw [ResponseCoefficients.encode_aggregate]
    unfold StructuredOpening.combine
    apply Finset.sum_congr rfl
    intro row _
    rw [correct row]

/-- Decode a nearby table from the frozen source, then choose a differing
structured lane using only the literal column request and its history. -/
def nativeSelect (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (history : List Observation) (key : Input) :
    Option (Lane (Symbol ctx)) := do
  let decoded ← SingleOpeningChallengeLink.parse key
  let source ← SingleOpeningFirstFieldSource.recover dummy history decoded.field
  let table ← ResponseCoefficients.nearbySource (domain32 ctx primitive size) (recovered dummy decoded source)
    (word dummy ctx decoded source size) 8
  let family := nativeLane dummy ctx primitive size decoded source table
  if different : ∃ lane, (family lane).reference ≠ (family lane).response then
    some (family (Classical.choose different))
  else none

theorem native_lifetime {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) :
    law {world | ∃ position, firstReadPacketTest
      (fun packet key => test (nativeSelect dummy ctx primitive size packet.2 key))
      (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^139) ∂law :=
  lifetime program (nativeSelect dummy ctx primitive size)

theorem accepted_lanes {A Memory : Type} (program : Program A) (world : World) (dummy : Digest)
    (ctx : Context) (work : NativeGoldPcsWorkers.Prepared) (sample : NativeIndexRequest.Result)
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 ctx choose fuel memory work)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (cut : NativeFinalPairedAvailability.AtCut program dummy world ctx (SingleOpeningColumnLaw.input receipt world))
    (domain : ctx.parameters.code.blocks.val = 32) (quota : ctx.parameters.queries.val = 128)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (responseFits : (SingleOpeningColumnLaw.payload ctx.opening).length < TranscriptFrame.lengthLimit)
    (reference : Coefficients ctx) :
    ∀ lane, (nativeLane dummy ctx origin.primitive size cut.decoded cut.source reference lane).accepts
      (nativeDraw (SingleOpeningColumnLaw.input receipt world) world) := by
  have framed := accepted.1
  obtain ⟨before, parent, valid, fits⟩ := framed
  have retained := SingleOpeningFirstFieldSource.recover_append dummy (runPrefix cut.read.position program world).run.2
    ((run program world).run.2.drop cut.read.position) cut.decoded.field cut.source cut.frozen
  rw [cut.read.history, List.take_append_drop] at retained
  obtain ⟨draw, _, ordered, checks⟩ := SingleOpeningSelectedChecks.recovered_checks dummy receipt origin choose fuel memory
    (run program world).run.2 cut.decoded cut.source retained accepted ((OracleProgram.run_replay program).truthful world)
    safe before parent valid fits responseFits cut.parsed
  have shape := NativeIndexRequest.accepted_shape _ _ _ _ world sample receipt.column_request
  obtain ⟨native, typed⟩ := NativeGoldPcsDraws.typed_complete 5 128 sample.draws (shape.1.trans quota)
    (by change ∀ value ∈ sample.draws, value < 32; rw [← domain]; exact shape.2.2.2.2.1)
  have raw := NativeGoldKeySwitchInputRadixQuote.raw_draw_of_receipt ctx world receipt domain quota native typed
  rw [← NativeGoldPcsDraws.typed_values 5 128 sample.draws native typed] at ordered
  intro lane
  refine ⟨cut.inside, ?_⟩
  rw [raw]
  intro index
  have inside : index.val < ctx.parameters.queries.val := by rw [quota]; exact index.isLt
  let original : Fin ctx.parameters.queries.val := ⟨index.val, inside⟩
  have values := congrArg (fun values : List ℕ => values[index.val]?) ordered
  simp only [List.getElem?_map, List.getElem?_ofFn, dite_eq_left inside, dite_eq_left index.isLt, Option.map_some] at values
  have same : draw original = (finCongr size.symm) (native index) := Fin.ext (Option.some.inj values)
  have check := checks (.inr lane) original
  rw [same] at check
  exact check

theorem native_observed {A : Type} (program : Program A) (world : World) (dummy : Digest)
    (ctx : Context) [NeZero ctx.parameters.code.blockWidth.val] (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (key : Input) (cut : NativeFinalPairedAvailability.AtCut program dummy world ctx key)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (messages : ctx.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients ctx)
    (near : ResponseCoefficients.nearbySource (domain32 ctx primitive size) (recovered dummy cut.decoded cut.source)
      (word dummy ctx cut.decoded cut.source size) 8 = some reference)
    (different : ∃ lane, (nativeLane dummy ctx primitive size cut.decoded cut.source reference lane).reference ≠
      (nativeLane dummy ctx primitive size cut.decoded cut.source reference lane).response)
    (checks : ∀ lane, (nativeLane dummy ctx primitive size cut.decoded cut.source reference lane).accepts (nativeDraw key world)) :
    firstReadPacketTest (fun packet key => test (nativeSelect dummy ctx primitive size packet.2 key))
      (runPrefix cut.read.position program world).run world := by
  let chosen := Classical.choose different
  have decoded : nativeSelect dummy ctx primitive size (runPrefix cut.read.position program world).run.2 key =
      some (nativeLane dummy ctx primitive size cut.decoded cut.source reference chosen) := by
    simp only [nativeSelect, cut.parsed, Option.bind_eq_bind, Option.bind_some, cut.frozen, near, dite_eq_left different, chosen]
  have discrepancies : (ResponseCoefficients.sourceDiscrepancies (domain32 ctx primitive size)
      (recovered dummy cut.decoded cut.source) (word dummy ctx cut.decoded cut.source size) reference).card ≤ 8 := by
    unfold ResponseCoefficients.nearbySource at near
    split at near
    · rename_i existsReference
      rw [← Option.some.inj near]
      exact Classical.choose_spec existsReference
    · contradiction
  exact at_read program world (nativeSelect dummy ctx primitive size) key cut.read _ decoded
    (native_eligible dummy ctx primitive size cut.decoded cut.source reference chosen messages discrepancies
      (Classical.choose_spec different)) (checks chosen)

theorem native_test_congr {A : Type} (dummy : Digest) (left right : Context)
    (parameters : left.parameters = right.parameters)
    (primitiveLeft : GoldCommonSourceTable.Primitive left.parameters)
    (primitiveRight : GoldCommonSourceTable.Primitive right.parameters)
    (sizeLeft : 2^NativeGoldBlockCode.logSize left.parameters.code = 32)
    (sizeRight : 2^NativeGoldBlockCode.logSize right.parameters.code = 32)
    (packet : (Program A ⊕ A) × List Observation) (world : World) :
    firstReadPacketTest (fun old key => test (nativeSelect dummy left primitiveLeft sizeLeft old.2 key)) packet world ↔
    firstReadPacketTest (fun old key => test (nativeSelect dummy right primitiveRight sizeRight old.2 key)) packet world := by
  cases left
  cases right
  simp only at parameters
  cases parameters
  rfl

theorem coefficientsType {left right : Context} (parameters : left.parameters = right.parameters) :
    Coefficients left = Coefficients right := by
  cases left
  cases right
  simp only at parameters
  cases parameters
  rfl

theorem nearby_congr (dummy : Digest) (left right : Context)
    (parameters : left.parameters = right.parameters)
    (primitiveLeft : GoldCommonSourceTable.Primitive left.parameters)
    (primitiveRight : GoldCommonSourceTable.Primitive right.parameters)
    (sizeLeft : 2^NativeGoldBlockCode.logSize left.parameters.code = 32)
    (sizeRight : 2^NativeGoldBlockCode.logSize right.parameters.code = 32)
    (first second : View) (firstSource secondSource : Log)
    (context : first.field.data.context = second.field.data.context)
    (root : first.field.data.root = second.field.data.root) (source : firstSource = secondSource) :
    cast (congrArg Option (coefficientsType parameters))
      (ResponseCoefficients.nearbySource (domain32 left primitiveLeft sizeLeft)
        (recovered dummy first firstSource) (word dummy left first firstSource sizeLeft) 8) =
      ResponseCoefficients.nearbySource (domain32 right primitiveRight sizeRight)
        (recovered dummy second secondSource) (word dummy right second secondSource sizeRight) 8 := by
  cases left
  cases right
  simp only at parameters
  cases parameters
  subst secondSource
  have available : recovered dummy first firstSource = recovered dummy second firstSource := by
    unfold recovered
    rw [context, root]
  have raw : word dummy _ first firstSource sizeLeft = word dummy _ second firstSource sizeRight := by
    unfold word SingleOpeningConcreteColumnFamily.source
    rw [context, root]
    rfl
  change ResponseCoefficients.nearbySource _ _ _ 8 = ResponseCoefficients.nearbySource _ _ _ 8
  rw [available, raw]
  rfl

theorem shared_reference {A : Type} (program : Program A) (world : World) (dummy : Digest)
    {left right : Context} {early late : Input}
    (first : NativeFinalPairedAvailability.AtCut program dummy world left early)
    (second : NativeFinalPairedAvailability.AtCut program dummy world right late)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (primitiveLeft : GoldCommonSourceTable.Primitive left.parameters)
    (primitiveRight : GoldCommonSourceTable.Primitive right.parameters)
    (sizeLeft : 2^NativeGoldBlockCode.logSize left.parameters.code = 32)
    (sizeRight : 2^NativeGoldBlockCode.logSize right.parameters.code = 32)
    (reference : Coefficients left)
    (near : ResponseCoefficients.nearbySource (domain32 left primitiveLeft sizeLeft)
      (recovered dummy first.decoded first.source) (word dummy left first.decoded first.source sizeLeft) 8 = some reference) :
    ResponseCoefficients.nearbySource (domain32 right primitiveRight sizeRight)
      (recovered dummy second.decoded second.source) (word dummy right second.decoded second.source sizeRight) 8 =
      some (cast (coefficientsType parameters) reference) := by
  obtain ⟨context, rootAt, log⟩ := NativeFinalPairedAvailability.shared_snapshot first second parameters root
  have same := nearby_congr dummy left right parameters primitiveLeft primitiveRight sizeLeft sizeRight
    first.decoded second.decoded first.source second.source context rootAt log
  rw [near] at same
  rw [← same]
  cases left
  cases right
  simp only at parameters
  cases parameters
  rfl

theorem accepted_claim_or_event {A Memory : Type} (program : Program A) (world : World) (dummy : Digest)
    (ctx : Context) (work : NativeGoldPcsWorkers.Prepared) (sample : NativeIndexRequest.Result)
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 ctx choose fuel memory work)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (cut : NativeFinalPairedAvailability.AtCut program dummy world ctx (SingleOpeningColumnLaw.input receipt world))
    (domain : ctx.parameters.code.blocks.val = 32) (quota : ctx.parameters.queries.val = 128)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (responseFits : (SingleOpeningColumnLaw.payload ctx.opening).length < TranscriptFrame.lengthLimit)
    (reference : Coefficients ctx)
    (near : ResponseCoefficients.nearbySource (domain32 ctx origin.primitive size) (recovered dummy cut.decoded cut.source)
      (word dummy ctx cut.decoded cut.source size) 8 = some reference) :
    SingleOpeningRectangularData.claimed ctx =
      matrixEvaluation
        (SingleOpeningFixedResponseData.left ctx.parameters ctx.query)
        (SingleOpeningFixedResponseData.right ctx.parameters ctx.query)
        (RectangularMatrixResponse.extractTable (domain32 ctx origin.primitive size) origin.capacity
          (fun position row => BlockEncoder.encode (domain32 ctx origin.primitive size) (reference row) position)) ∨
      firstReadPacketTest (fun packet key => test (nativeSelect dummy ctx origin.primitive size packet.2 key))
        (runPrefix cut.read.position program world).run world := by
  let domain := domain32 ctx origin.primitive size
  have code := NativeGoldBlockCode.build_spec origin.tables origin.request.message origin.request.block origin.request.blowup
    ctx.parameters.code origin.constructed
  let : NeZero ctx.parameters.code.blockWidth.val := ⟨by rw [code.blockEq]; exact code.dimensions.2.1⟩
  let : NeZero ctx.parameters.code.messageBlocks.val := ⟨by rw [messages]; decide⟩
  by_cases different : ∃ lane, (nativeLane dummy ctx origin.primitive size cut.decoded cut.source reference lane).reference ≠
      (nativeLane dummy ctx origin.primitive size cut.decoded cut.source reference lane).response
  · exact Or.inr (native_observed program world dummy ctx origin.primitive _ cut size messages reference near different
      (accepted_lanes program world dummy ctx work sample receipt origin choose fuel memory accepted safe cut
        ‹ctx.parameters.code.blocks.val = 32› quota size responseFits reference))
  · left
    have copy := accepted
    obtain ⟨⟨before, parent, valid, fits⟩, completion, next, executed, status, _⟩ := copy
    have prepared := (NativeGoldPcsProgram.completed_origin ctx choose fuel memory world work completion executed).prepared
    have claim := SingleOpeningRectangularData.accepted_claim ctx world work prepared choose fuel memory completion
      executed next status
    obtain ⟨_, _, _, _, _, evaluation, _, queryAt, _, _, _, _, _⟩ :=
      SingleOpeningPreparedChallenge.parsed_origin receipt prepared before parent valid fits responseFits cut.decoded cut.parsed
    have lanes : (fun lane => BlockEncoder.encode domain
        (ResponseCoefficients.aggregate (RectangularMatrixResponse.weights
          (SingleOpeningFixedResponseData.left ctx.parameters ctx.query) lane) reference)) =
      fun lane => BlockEncoder.encode domain (RowLayout.padded (m := ctx.parameters.code.messageBlocks.val)
        (SingleOpeningRectangularData.messages ctx ctx.opening.evaluation.val lane)) := by
      funext lane
      have equal := not_ne_iff.mp (fun diff => different ⟨lane, diff⟩)
      change BlockEncoder.encode domain
          (ResponseCoefficients.aggregate (RectangularMatrixResponse.weights
            (SingleOpeningFixedResponseData.left ctx.parameters cut.decoded.field.data.query) lane) reference) =
        BlockEncoder.encode domain (RowLayout.padded (m := ctx.parameters.code.messageBlocks.val)
          (SingleOpeningRectangularData.messages ctx cut.decoded.column.opening.evaluation.val lane)) at equal
      rw [queryAt, evaluation] at equal
      exact equal
    have enough : ctx.parameters.code.messageBlocks.val ≤ Fintype.card Position := by rw [messages, Fintype.card_fin]; decide
    have coded : CommonSource.RowsIn (BlockCode.code domain ctx.parameters.code.messageBlocks.val
        ctx.parameters.code.blockWidth.val) (fun position row => BlockEncoder.encode domain (reference row) position) :=
      fun row => BlockEncoder.encode_mem_code _ _
    rw [← SingleOpeningFixedResponseData.right_native ctx world work prepared] at claim
    rw [claim, ← RectangularMatrixResponse.finishEncoded_padded domain enough origin.capacity, ← lanes]
    simpa only [ResponseCoefficients.encode_aggregate] using
      RectangularMatrixResponse.finish_structured_eq_evaluation domain enough origin.capacity
        (SingleOpeningFixedResponseData.left ctx.parameters ctx.query)
        (SingleOpeningFixedResponseData.right ctx.parameters ctx.query)
        (fun position row => BlockEncoder.encode domain (reference row) position) coded

open NativeFinalPairedAvailability (AtCut AcceptedReceipt)

def Near {A : Type} {program : Program A} {world : World} {dummy : Digest} {ctx : Context} {key : Input}
    (cut : AtCut program dummy world ctx key) (origin : CacheBackedSingleOpening.Origin ctx)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (reference : Coefficients ctx) : Prop :=
  ResponseCoefficients.nearbySource (domain32 ctx origin.primitive size)
    (recovered dummy cut.decoded cut.source) (word dummy ctx cut.decoded cut.source size) 8 = some reference

def Claim (ctx : Context) (origin : CacheBackedSingleOpening.Origin ctx)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (reference : Coefficients ctx) : Prop :=
  SingleOpeningRectangularData.claimed ctx =
    matrixEvaluation
      (SingleOpeningFixedResponseData.left ctx.parameters ctx.query)
      (SingleOpeningFixedResponseData.right ctx.parameters ctx.query)
      (RectangularMatrixResponse.extractTable (domain32 ctx origin.primitive size) origin.capacity
        (fun position row => BlockEncoder.encode (domain32 ctx origin.primitive size) (reference row) position))

theorem cut_claim_or_event {A Memory : Type} (program : Program A) (world : World) (dummy : Digest)
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients ctx) (near : Near cut evidence.origin evidence.size reference) :
    Claim ctx evidence.origin evidence.size reference ∨
      firstReadPacketTest (fun packet input => test (nativeSelect dummy ctx evidence.origin.primitive evidence.size packet.2 input))
        (runPrefix cut.read.position program world).run world := by
  obtain ⟨work, sample, receipt, rfl, origin, choose, fuel, memory, accepted, domain, quota, size, fits⟩ := evidence
  exact accepted_claim_or_event program world dummy ctx work sample receipt origin choose fuel memory accepted
    safe cut domain quota size messages fits reference near

theorem paired_claims_or_event {A LeftMemory RightMemory : Type} (program : Program A) (world : World) (dummy : Digest)
    {left right : Context} {early late : Input}
    (first : AtCut program dummy world left early) (second : AtCut program dummy world right late)
    (leftReceipt : AcceptedReceipt (Memory := LeftMemory) program world left early)
    (rightReceipt : AcceptedReceipt (Memory := RightMemory) program world right late)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (messages : left.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients left) (near : Near first leftReceipt.origin leftReceipt.size reference) :
    (Claim left leftReceipt.origin leftReceipt.size reference ∧
      Claim right rightReceipt.origin rightReceipt.size (cast (coefficientsType parameters) reference)) ∨
      ∃ position, (position = first.read.position ∨ position = second.read.position) ∧
        firstReadPacketTest
        (fun packet key => test (nativeSelect dummy left leftReceipt.origin.primitive leftReceipt.size packet.2 key))
        (runPrefix position program world).run world := by
  have rightNear : Near second rightReceipt.origin rightReceipt.size (cast (coefficientsType parameters) reference) :=
    shared_reference program world dummy first second parameters root leftReceipt.origin.primitive
      rightReceipt.origin.primitive leftReceipt.size rightReceipt.size reference near
  have rightMessages : right.parameters.code.messageBlocks.val = 8 := by rw [← parameters]; exact messages
  rcases cut_claim_or_event program world dummy first leftReceipt safe messages reference near with firstClaim | event
  · rcases cut_claim_or_event program world dummy second rightReceipt safe rightMessages _ rightNear with secondClaim | event
    · exact Or.inl ⟨firstClaim, secondClaim⟩
    · exact Or.inr ⟨second.read.position, Or.inr rfl,
        (native_test_congr dummy left right parameters leftReceipt.origin.primitive rightReceipt.origin.primitive
          leftReceipt.size rightReceipt.size _ world).mpr event⟩
  · exact Or.inr ⟨first.read.position, Or.inl rfl, event⟩

/-- Failure of either claim against the shared nearby table costs one
lifetime test for the allocated code parameters. -/
def PairedFailure {A : Type} (program : Program A) (dummy : Digest) (allocated : Context) (world : World)
    (provenance : Input → Input → Context → Prop := fun _ _ _ => True) : Prop :=
  ∃ (left right : Context) (early late : Input)
    (first : AtCut program dummy world left early) (_second : AtCut program dummy world right late)
    (leftMemory rightMemory : Type)
    (leftReceipt : AcceptedReceipt (Memory := leftMemory) program world left early)
    (rightReceipt : AcceptedReceipt (Memory := rightMemory) program world right late)
    (parameters : left.parameters = right.parameters) (reference : Coefficients left),
    left.parameters = allocated.parameters ∧ left.root = right.root ∧
    left.parameters.code.messageBlocks.val = 8 ∧
    (¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) ∧
    Near first leftReceipt.origin leftReceipt.size reference ∧
    ¬ (Claim left leftReceipt.origin leftReceipt.size reference ∧
      Claim right rightReceipt.origin rightReceipt.size (cast (coefficientsType parameters) reference)) ∧
    provenance early late right

theorem PairedFailure.erase {A : Type} {program : Program A} {dummy : Digest} {allocated : Context}
    {world : World} {provenance : Input → Input → Context → Prop}
    (failure : PairedFailure program dummy allocated world provenance) : PairedFailure program dummy allocated world := by
  obtain ⟨left, right, early, late, first, second, leftMemory, rightMemory, leftReceipt, rightReceipt,
    parameters, reference, fixed, root, messages, safe, near, wrong, _⟩ := failure
  exact ⟨left, right, early, late, first, second, leftMemory, rightMemory, leftReceipt, rightReceipt,
    parameters, reference, fixed, root, messages, safe, near, wrong, trivial⟩

theorem paired_lifetime {A : Type} (program : Program A) (dummy : Digest) (allocated : Context)
    (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) :
    law {world | PairedFailure program dummy allocated world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^139) ∂law := by
  refine le_trans (measure_mono ?_) (native_lifetime program dummy allocated primitive size)
  intro world failure
  obtain ⟨left, right, early, late, first, second, leftMemory, rightMemory, leftReceipt, rightReceipt,
    parameters, reference, fixed, root, messages, safe, near, wrong, _⟩ := failure
  obtain ⟨position, _, event⟩ := (paired_claims_or_event program world dummy first second leftReceipt rightReceipt
    parameters root safe messages reference near).resolve_left wrong
  exact ⟨position, (native_test_congr dummy left allocated fixed leftReceipt.origin.primitive primitive
    leftReceipt.size size _ world).mp event⟩

end
end FormalProof4FHE.HasteBoots.NativeFinalFixedResponse
