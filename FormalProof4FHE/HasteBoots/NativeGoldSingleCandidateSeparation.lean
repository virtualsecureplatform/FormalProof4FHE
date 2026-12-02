module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
public import FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance
public import FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
public import FormalProof4FHE.HasteBoots.GoldCommonSourceTable
public import FormalProof4FHE.HasteBoots.SingleOpeningFieldColumnLaw
public import FormalProof4FHE.HasteBoots.SingleOpeningRandomLaw
public import FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog
@[expose] public section

/-! An accepted final-source single opening with eight distinct authenticated
columns selects a checkpoint candidate. The same ordered draw checks the
structured response and the random test matrix. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleCandidateSeparation
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldBlockCode (logSize)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open SingleOpeningRectangularAcceptance (View)
open SingleOpeningRectangularData
open SingleOpeningRectangularChecks (source Frozen)
open OracleSpec OracleComp
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

abbrev Position (ctx : Context) := Fin (2^logSize ctx.parameters.code)

def candidate (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Position ctx → Row ctx → Fin ctx.parameters.code.blockWidth.val → Goldilocks)
    (selected : known.powersetCard ctx.parameters.code.messageBlocks.val) :
    Position ctx → Row ctx → Fin ctx.parameters.code.blockWidth.val → Goldilocks :=
  let domain := GoldCommonSourceTable.domain ctx.parameters primitive
  fun position row => BlockEncoder.encode domain (ResponseCoefficients.sourceCandidate domain known raw selected row) position

def matrixBad (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Position ctx → Row ctx → Fin ctx.parameters.code.blockWidth.val → Goldilocks)
    (matrix : Fin ctx.parameters.width.val → Row ctx → Goldilocks) : Prop :=
  ∃ selected position, candidate ctx primitive known raw selected position ≠ raw position ∧
    ∀ lane, StructuredOpening.combine (matrix lane) (candidate ctx primitive known raw selected) position =
      StructuredOpening.combine (matrix lane) raw position

theorem uniform_bound (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Position ctx → Row ctx → Fin ctx.parameters.code.blockWidth.val → Goldilocks)
    (domainSize : 2^logSize ctx.parameters.code = 32)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (width : ctx.parameters.width.val = 4) :
    Pr{let matrix ← $ᵗ (Fin ctx.parameters.width.val → Row ctx → Goldilocks)}[
      matrixBad ctx primitive known raw matrix] ≤ (1 : ENNReal) / 2^227 := by
  have bound := RectangularMatrixOpeningKernel.uniform_weights_miss_some_candidate_column
    ctx.parameters.width.val raw (candidate ctx primitive known raw)
  change Pr{let matrix ← $ᵗ (Fin ctx.parameters.width.val → Row ctx → Goldilocks)}[
    matrixBad ctx primitive known raw matrix] ≤ _ at bound
  refine bound.trans ?_
  have positions : Fintype.card (Position ctx) = 32 := (Fintype.card_fin _).trans domainSize
  rw [ResponseCoefficients.sourceCandidate_index_card, positions, messageSize, width]
  have availableBound : known.card ≤ 32 := by
    simpa only [positions] using Finset.card_le_univ known
  have count : ((known.card.choose 8 * 32 : ℕ) : ENNReal) ≤ ((Nat.choose 32 8 * 32 : ℕ) : ENNReal) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right 32 (Nat.choose_le_choose 8 availableBound))
  have rate := ENNReal.coe_le_coe.mpr BalancedTwoOpeningColumns.final_candidate_weight_rate
  push_cast [ENNReal.coe_div] at rate
  exact (mul_le_mul' count le_rfl).trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using rate)

open MeasureTheory ProbabilityTheory in
/-- A checkpoint-fixed interpolation family is separated by the original
four-lane random matrix at its actual first read, with arbitrary retry fuel. -/
theorem conditional_matrix_bound {S A : Type} {ctx : Context} {world : World} {work : Prepared}
    {sample : NativeIndexRequest.Result} {past : World → NativeTranscript.Execution (S ⊕ A)}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (SingleOpeningRandomLaw.phase receipt).pending.input)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Position ctx → Row ctx → Fin ctx.parameters.code.blockWidth.val → Goldilocks)
    (domainSize : 2^logSize ctx.parameters.code = 32)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8) (width : ctx.parameters.width.val = 4) :
    (InputIndexedOracle.law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, ((NativeFieldMatrixLaw.values NativeFields.goldilocksModulus fuel ctx.parameters.width.val
        work.geometry.rows (SingleOpeningRandomLaw.phase receipt) other).map
          (SingleOpeningRandomLaw.reindex prepared)).elim False (matrixBad ctx primitive known raw)} ≤ (1 : ENNReal)/2^227 := by
  let state := { CheckpointExecution.empty (Input := InputIndexedOracle.Input)
    (Digest := Digest) NativeMerkleShapeFamily.shape with hash := JointHashCache.project (past world).run.2 }
  exact (SingleOpeningRandomLaw.first_read_eventual_le_uniform receipt prepared step replay
    NativeGoldColumnAuthentication.encoding (fun _ => 0) NativeMerkleShapeFamily.shape state rfl selected
    (matrixBad ctx primitive known raw)).trans (uniform_bound ctx primitive known raw domainSize messageSize width)

/-- The candidate obtained from eight distinct sampled columns fits every
ordered sample and realizes the original accepted scalar-vector claim. -/
theorem accepted_candidate {dummy : Digest} {ctx : Context} {world : World} {work : Prepared}
    {history : List Observation} {origin : CacheBackedSingleOpening.Origin ctx}
    (view : View dummy ctx world work history origin) (known : Finset (Position ctx)) :
    let raw := source ctx world work view.prepared (Frozen dummy view.context work view.log)
    (∀ i, view.draw i ∈ known) →
    ctx.parameters.code.messageBlocks.val ≤ (Finset.univ.image view.draw).card →
    (¬ matrixBad ctx origin.primitive known raw (Weights ctx world work view.prepared work.random)) →
    ∃ selected : known.powersetCard ctx.parameters.code.messageBlocks.val,
      (∀ i row, candidate ctx origin.primitive known raw selected (view.draw i) row = raw (view.draw i) row) ∧
      claimed ctx = matrixEvaluation (left ctx world work view.prepared) (right ctx world work view.prepared)
        (RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain ctx.parameters origin.primitive)
          origin.capacity (candidate ctx origin.primitive known raw selected)) := by
  dsimp only
  intro knownDraws enough separated
  let raw := source ctx world work view.prepared (Frozen dummy view.context work view.log)
  let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
  obtain ⟨subset, included, count⟩ := Finset.exists_subset_card_eq enough
  let selected : known.powersetCard ctx.parameters.code.messageBlocks.val :=
    ⟨subset, Finset.mem_powersetCard.mpr ⟨fun _ member => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (included member)
      exact knownDraws i, count⟩⟩
  have covers (pos) (member : pos ∈ selected.val) : ∃ i, view.draw i = pos := by
    obtain ⟨i, _, same⟩ := Finset.mem_image.mp (included member)
    exact ⟨i, same⟩
  refine ⟨selected, ?_, ?_⟩
  · intro i
    apply RectangularMatrixOpeningKernel.sampled_columns_fit_of_separating_weights domain known raw selected
      (Weights ctx world work view.prepared work.random) (messages ctx ctx.opening.test.val) view.draw
      covers view.randomChecks _ i (knownDraws i)
    intro pos _ ⟨row, differs⟩
    by_contra! allEqual
    exact separated ⟨selected, pos, fun equal => differs (congrFun equal row), allEqual⟩
  · have spec := NativeGoldBlockCode.build_spec origin.tables origin.request.message origin.request.block origin.request.blowup
      ctx.parameters.code origin.constructed
    have dimensions := NativeGoldBlockCodeMeaning.constructor_dimensions origin.tables origin.request.message origin.request.block
      origin.request.blowup ctx.parameters.code origin.constructed
    let : NeZero ctx.parameters.code.messageBlocks.val := ⟨Nat.ne_of_gt dimensions.1⟩
    let : NeZero ctx.parameters.code.blockWidth.val := ⟨by rw [spec.blockEq]; exact spec.dimensions.2.1⟩
    have enoughDomain : ctx.parameters.code.messageBlocks.val ≤ Fintype.card (Position ctx) := by
      simpa only [Fintype.card_fin] using Nat.le_of_lt dimensions.2.1
    rw [view.finishes]
    exact RectangularMatrixOpeningKernel.finish_eq_interpolated_on_columns domain enoughDomain origin.capacity
      selected.val count raw (ResponseCoefficients.sourceCandidate domain known raw selected)
      (ResponseCoefficients.sourceCandidate_fits domain known raw selected)
      (left ctx world work view.prepared) (right ctx world work view.prepared) (messages ctx ctx.opening.evaluation.val)
      view.draw covers view.structuredChecks

/-- The exact known-column set indexed by original code positions. -/
def knownAt (dummy context root : Digest) (code : NativeGoldBlockCode.Stored)
    (log : NativeRootFamilySourceSelection.Log) : Finset (Fin (2 ^ NativeGoldBlockCode.logSize code)) :=
  let tag : NativeMerkleShapeFamily.Tag :=
    (context, Fin.ofNat 64 (NativeGoldBlockCode.logSize code))
  Finset.univ.filter fun pos =>
    (NativeGoldRawAvailability.frozenPayload dummy NativeMerkleShapeFamily.height tag
      ⟨root, log⟩ (Fin.ofNat _ pos.val)).isSome

set_option maxHeartbeats 600000 in
/-- The exact accepted extraction draw uses recovered payloads in its own
immutable source checkpoint. -/
theorem accepted_draws_known {Memory : Type} (dummy : NativeRootMessage.Digest)
    (single : NativeGoldPcsExecution.Context) (world : World) (work : NativeGoldPcsWorkers.Prepared)
    (history : List NativeTranscript.Observation) (origin : CacheBackedSingleOpening.Origin single)
    (view : SingleOpeningRectangularAcceptance.View dummy single world work history origin)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world history single choose fuel memory work)
    (truthful : ObservationReplay.Agrees world history)
    (safe : ¬CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding
      dummy NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy history)) :
    ∀ index, view.draw index ∈ knownAt dummy view.context single.root
      single.parameters.code view.log := by
  obtain ⟨context, requests, log, hashed, computed, snapshots, checks⟩ :=
    SingleOpeningAvailability.accepted_has_source dummy world history truthful single choose fuel memory work accepted safe
  have sameContext := Option.some.inj (hashed.symm.trans view.hashed)
  subst context
  have sameLog := (SourceHistoryOwnerLog.of_snapshot dummy history view.context work.root 0 log
    (snapshots 0)).symm.trans (SourceHistoryOwnerLog.of_snapshot dummy history view.context work.root 0
      view.log (view.snapshots 0))
  subst log
  let height := NativeMerkleShapeFamily.height
  let tag := SingleOpeningAvailability.tag view.context work
  have tagEq := SingleOpeningSelectedWord.prepared_tag view.context single world work view.prepared origin
  have rootEq := (NativeGoldPcsOpeningChecks.prepared_parameters single.tables single.parameters single.transcript
    single.root single.query single.claimed single.opening single.fieldFuel world work view.prepared).2.2
  have spec := NativeGoldRawRequests.entries_spec height tag work.root work.jobs requests computed
  intro index
  have sampled : (view.draw index).val ∈ view.sample.draws := by
    rw [← view.ordered]
    exact List.mem_map.mpr ⟨view.draw index, List.mem_ofFn.mpr ⟨index, rfl⟩, rfl⟩
  have requested : (view.draw index).val ∈ work.jobs.map NativeGoldColumnWorker.Job.index := by
    rw [view.jobs, NativeIndexRequest.mem_distinct]
    exact sampled
  obtain ⟨job, jobMember, jobEq⟩ := List.mem_map.mp requested
  have jobRequested : job ∈ requests.map Prod.fst := by rw [spec.1]; exact jobMember
  obtain ⟨entry, member, entryEq⟩ := List.mem_map.mp jobRequested
  obtain ⟨inside, leaf, siblings, _, sameRequest⟩ :=
    NativeGoldRawRequests.fromJob_spec height tag work.root entry.1 entry.2 (spec.2 entry member)
  have samePosition : Fin.ofNat (2 ^ height tag) (view.draw index).val = ⟨entry.1.index, inside⟩ := by
    apply Fin.ext
    have equal := (congrArg NativeGoldColumnWorker.Job.index entryEq).trans jobEq
    change (view.draw index).val % 2 ^ height tag = entry.1.index
    rw [← equal]
    exact Nat.mod_eq_of_lt inside
  have known := (checks entry member).2.2
  rw [sameRequest] at known
  have recovered := (Finset.mem_filter.mp known).2
  change (NativeGoldRawAvailability.frozenPayload dummy height tag ⟨work.root, view.log⟩
    ⟨entry.1.index, inside⟩).isSome = true at recovered
  rw [← samePosition, rootEq] at recovered
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  let present (t : NativeMerkleShapeFamily.Tag) :=
    (NativeGoldRawAvailability.frozenPayload dummy height t ⟨single.root, view.log⟩
      (Fin.ofNat _ (view.draw index).val)).isSome
  exact (congrArg present tagEq).symm.trans recovered

/-- The actual accepted draw supplies the recovered-column premise for the
interpolation candidate, through the immutable native source checkpoint. -/
theorem accepted_checkpoint_candidate {Memory : Type} {dummy : Digest} {ctx : Context}
    {world : World} {work : Prepared} {history : List Observation} {origin : CacheBackedSingleOpening.Origin ctx}
    (view : View dummy ctx world work history origin)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world history ctx choose fuel memory work)
    (truthful : ObservationReplay.Agrees world history)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy history)) :
    let known := knownAt dummy view.context ctx.root ctx.parameters.code view.log
    let raw := source ctx world work view.prepared (Frozen dummy view.context work view.log)
    ctx.parameters.code.messageBlocks.val ≤ (Finset.univ.image view.draw).card →
    (¬ matrixBad ctx origin.primitive known raw (Weights ctx world work view.prepared work.random)) →
    ∃ selected : known.powersetCard ctx.parameters.code.messageBlocks.val,
      (∀ i row, candidate ctx origin.primitive known raw selected (view.draw i) row = raw (view.draw i) row) ∧
      claimed ctx = matrixEvaluation (left ctx world work view.prepared) (right ctx world work view.prepared)
        (RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain ctx.parameters origin.primitive)
          origin.capacity (candidate ctx origin.primitive known raw selected)) :=
  accepted_candidate view _
    (accepted_draws_known dummy ctx world work history origin view
      choose fuel memory accepted truthful safe)

/-- Eight sampled columns fitting a preselected coefficient table suffice
to bind the actual structured finish to that table. -/
theorem claim_eq_of_fitting_draws {dummy : Digest} {ctx : Context} {world : World} {work : Prepared}
    {history : List Observation} {origin : CacheBackedSingleOpening.Origin ctx}
    (view : View dummy ctx world work history origin) (fitting : Finset (Position ctx))
    (coefficients : Row ctx → Fin ctx.parameters.code.messageBlocks.val → Fin ctx.parameters.code.blockWidth.val → Goldilocks) :
    let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
    let raw := source ctx world work view.prepared (Frozen dummy view.context work view.log)
    (∀ position ∈ fitting, ∀ row, BlockEncoder.encode domain (coefficients row) position = raw position row) →
    ctx.parameters.code.messageBlocks.val ≤ (fitting ∩ Finset.univ.image view.draw).card →
    claimed ctx = matrixEvaluation (left ctx world work view.prepared) (right ctx world work view.prepared)
      (RectangularMatrixResponse.extractTable domain origin.capacity
        (fun position row => BlockEncoder.encode domain (coefficients row) position)) := by
  dsimp only
  intro fits covered
  have spec := NativeGoldBlockCode.build_spec origin.tables origin.request.message origin.request.block origin.request.blowup
    ctx.parameters.code origin.constructed
  have dimensions := NativeGoldBlockCodeMeaning.constructor_dimensions origin.tables origin.request.message origin.request.block
    origin.request.blowup ctx.parameters.code origin.constructed
  let : NeZero ctx.parameters.code.messageBlocks.val := ⟨Nat.ne_of_gt dimensions.1⟩
  let : NeZero ctx.parameters.code.blockWidth.val := ⟨by rw [spec.blockEq]; exact spec.dimensions.2.1⟩
  have enoughDomain : ctx.parameters.code.messageBlocks.val ≤ Fintype.card (Position ctx) := by
    simpa only [Fintype.card_fin] using Nat.le_of_lt dimensions.2.1
  rw [view.finishes]
  exact RectangularMatrixOpeningKernel.finish_eq_of_enough_known_draws _ enoughDomain origin.capacity fitting _
    coefficients fits (left ctx world work view.prepared) (right ctx world work view.prepared) (messages ctx ctx.opening.evaluation.val)
    view.draw covered view.structuredChecks

/-- With 22 recovered columns, a candidate within seven disagreements is
the unique nearby coefficient table selected from the frozen checkpoint. -/
theorem candidate_eq_nearby (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Position ctx → Row ctx → Fin ctx.parameters.code.blockWidth.val → Goldilocks)
    (selected : known.powersetCard ctx.parameters.code.messageBlocks.val)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8) (enough : 22 ≤ known.card)
    (near : (ResponseCoefficients.sourceDiscrepancies (GoldCommonSourceTable.domain ctx.parameters primitive) known raw
      (ResponseCoefficients.sourceCandidate (GoldCommonSourceTable.domain ctx.parameters primitive) known raw selected)).card ≤ 7) :
    ResponseCoefficients.nearbySource (GoldCommonSourceTable.domain ctx.parameters primitive) known raw 7 =
      some (ResponseCoefficients.sourceCandidate (GoldCommonSourceTable.domain ctx.parameters primitive) known raw selected) :=
  ResponseCoefficients.nearbySource_eq_some _ known raw 7 _ near (by rw [messageSize]; exact enough)

/-- The fitting set of a nearby checkpoint decoder is fixed before the draw.
Its complement in the recovered set is exactly its disagreement set. -/
theorem nearby_fitting_set (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Position ctx → Row ctx → Fin ctx.parameters.code.blockWidth.val → Goldilocks)
    (coefficients : Row ctx → Fin ctx.parameters.code.messageBlocks.val → Fin ctx.parameters.code.blockWidth.val → Goldilocks)
    (nearby : ResponseCoefficients.nearbySource (GoldCommonSourceTable.domain ctx.parameters primitive) known raw 7 = some coefficients)
    (enough : 14 ≤ known.card) :
    let domain := GoldCommonSourceTable.domain ctx.parameters primitive
    let fitting := known \ ResponseCoefficients.sourceDiscrepancies domain known raw coefficients
    fitting ⊆ known ∧ 7 ≤ fitting.card ∧ (known \ fitting).card ≤ 7 ∧
      ∀ position ∈ fitting, ∀ row, BlockEncoder.encode domain (coefficients row) position = raw position row := by
  classical
  dsimp only
  let domain := GoldCommonSourceTable.domain ctx.parameters primitive
  let bad := ResponseCoefficients.sourceDiscrepancies domain known raw coefficients
  have near : bad.card ≤ 7 := by
    unfold ResponseCoefficients.nearbySource at nearby
    split at nearby
    · rename_i found
      have equal := Option.some.inj nearby
      unfold bad
      rw [← equal]
      exact Classical.choose_spec found
    · contradiction
  have inside : bad ⊆ known := by
    intro position member
    simp only [bad, ResponseCoefficients.sourceDiscrepancies, Finset.mem_filter] at member
    exact member.1
  have partition := Finset.card_sdiff_add_card_eq_card inside
  have complement : known \ (known \ bad) = bad := by
    ext position
    by_cases mem : position ∈ bad
    · simp [mem, inside mem]
    · simp [mem]
  change (known \ bad) ⊆ known ∧ 7 ≤ (known \ bad).card ∧ (known \ (known \ bad)).card ≤ 7 ∧
    ∀ position ∈ known \ bad, ∀ row, BlockEncoder.encode domain (coefficients row) position = raw position row
  refine ⟨Finset.sdiff_subset, by omega, by simpa only [complement] using near, ?_⟩
  intro position fitting row
  obtain ⟨present, clean⟩ := Finset.mem_sdiff.mp fitting
  by_contra differs
  apply clean
  simp only [bad, ResponseCoefficients.sourceDiscrepancies, Finset.mem_filter]
  exact ⟨present, ⟨row, differs⟩⟩

set_option maxHeartbeats 500000 in
/-- For the frozen nearby table, failure of the accepted claim to
match it implies fewer than eight distinct fitting positions in the draw. -/
theorem nearby_claim_or_few {dummy : Digest} {ctx : Context} {world : World} {work : Prepared}
    {history : List Observation} {origin : CacheBackedSingleOpening.Origin ctx}
    (view : View dummy ctx world work history origin) (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (coefficients : Row ctx → Fin ctx.parameters.code.messageBlocks.val → Fin ctx.parameters.code.blockWidth.val → Goldilocks) :
    let known := knownAt dummy view.context ctx.root ctx.parameters.code view.log
    let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
    let raw := source ctx world work view.prepared (Frozen dummy view.context work view.log)
    let fitting := known \ ResponseCoefficients.sourceDiscrepancies domain known raw coefficients
    ResponseCoefficients.nearbySource domain known raw 7 = some coefficients →
    14 ≤ known.card →
    claimed ctx = matrixEvaluation (left ctx world work view.prepared) (right ctx world work view.prepared)
      (RectangularMatrixResponse.extractTable domain origin.capacity
        (fun position row => BlockEncoder.encode domain (coefficients row) position)) ∨
      (fitting ∩ Finset.univ.image view.draw).card < 8 := by
  dsimp only
  intro nearby enough
  let known := knownAt dummy view.context ctx.root ctx.parameters.code view.log
  let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
  let raw := source ctx world work view.prepared (Frozen dummy view.context work view.log)
  let fitting := known \ ResponseCoefficients.sourceDiscrepancies domain known raw coefficients
  have fits : ∀ position ∈ fitting, ∀ row, BlockEncoder.encode domain (coefficients row) position = raw position row :=
    (nearby_fitting_set ctx origin.primitive known raw coefficients nearby enough).2.2.2
  by_cases covered : 8 ≤ (fitting ∩ Finset.univ.image view.draw).card
  · have coveredMessage : ctx.parameters.code.messageBlocks.val ≤ (fitting ∩ Finset.univ.image view.draw).card := by
      rw [messageSize]
      exact covered
    exact Or.inl (claim_eq_of_fitting_draws view fitting coefficients fits coveredMessage)
  · exact Or.inr (Nat.lt_of_not_ge covered)


open MeasureTheory ProbabilityTheory in
/-- An actual final-source single column key sees the same ordered 128
draws even when the field collector is recovered after the first read. -/
theorem small_sample_conditional {S A : Type} {past : World → NativeTranscript.Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past)
    (profile : Digest) (view : SingleOpeningChallengeLink.View) (input : InputIndexedOracle.Input)
    (parsed : SingleOpeningChallengeLink.parse input = some view)
    (step : S → OracleMachine.Command S A) (world : World)
    (selected : CausalStreamExposure.firstRead step (past world).run = some input)
    (domainSize : view.column.index.domain.val = 32) (queryCount : view.column.index.count.val = 128) :
    (InputIndexedOracle.law[|{other | (past other).run = (past world).run}])
      {other | SingleOpeningFieldColumnLaw.event profile 0 view 5
        (fun _ draw => (Finset.univ.image draw).card < 8) other} ≤ (1 : ENNReal)/2^258 := by
  have positive : InputIndexedOracle.law {other | (past other).run = (past world).run} ≠ 0 := by
    rw [ObservationReplay.fiber_eq_assignment replay world]
    exact OraclePosterior.assignment_ne_zero _ _
  let := cond_isProbabilityMeasure (μ := InputIndexedOracle.law) positive
  rw [SingleOpeningFieldColumnLaw.conditional_uniform replay profile 0 view input parsed step world selected 5
    (show view.column.index.domain.val = 2^5 from domainSize)]
  calc
    _ ≤ ∫⁻ _current, (1 : ENNReal)/2^258 ∂InputIndexedOracle.law[|{other | (past other).run = (past world).run}] := by
      apply lintegral_mono
      intro current
      exact BalancedTwoOpeningColumns.final_distinct_draws_coverage
        (show Fintype.card (Fin (2^5)) = 32 from Fintype.card_fin _) view.column.index.count.val queryCount
    _ = _ := by simp


open MeasureTheory ProbabilityTheory in
/-- For a fixed set of fitting positions with at most seven recovered
nonfitting columns, an accepted draw rarely contains fewer than eight
distinct fitting columns. The event requires all original draws recovered. -/
theorem fitting_coverage_conditional {S A : Type} {past : World → NativeTranscript.Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past)
    (profile : Digest) (view : SingleOpeningChallengeLink.View) (input : InputIndexedOracle.Input)
    (parsed : SingleOpeningChallengeLink.parse input = some view)
    (step : S → OracleMachine.Command S A) (world : World)
    (selected : CausalStreamExposure.firstRead step (past world).run = some input)
    (domainSize : view.column.index.domain.val = 32) (queryCount : view.column.index.count.val = 128)
    (known fitting : Finset (Fin (2^5))) (included : fitting ⊆ known)
    (enough : 7 ≤ fitting.card) (fewNonfitting : (known \ fitting).card ≤ 7) :
    (InputIndexedOracle.law[|{other | (past other).run = (past world).run}])
      {other | SingleOpeningFieldColumnLaw.event profile 0 view 5
        (fun _ draw => (∀ i, draw i ∈ known) ∧ (fitting ∩ Finset.univ.image draw).card < 8) other} ≤
      (1 : ENNReal)/2^133 := by
  have positive : InputIndexedOracle.law {other | (past other).run = (past world).run} ≠ 0 := by
    rw [ObservationReplay.fiber_eq_assignment replay world]
    exact OraclePosterior.assignment_ne_zero _ _
  let := cond_isProbabilityMeasure (μ := InputIndexedOracle.law) positive
  rw [SingleOpeningFieldColumnLaw.conditional_uniform replay profile 0 view input parsed step world selected 5
    (show view.column.index.domain.val = 2^5 from domainSize)]
  calc
    _ ≤ ∫⁻ _current, (1 : ENNReal)/2^133 ∂InputIndexedOracle.law[|{other | (past other).run = (past world).run}] := by
      apply lintegral_mono
      intro current
      exact BalancedTwoOpeningColumns.final_fitting_available_coverage known fitting
        (show Fintype.card (Fin (2^5)) = 32 from Fintype.card_fin _) view.column.index.count.val queryCount
        included enough fewNonfitting
    _ = _ := by simp


open MeasureTheory ProbabilityTheory in
/-- A checkpoint with at most fifteen recovered columns rarely contains
every accepted sample, including when the column key was prequeried. -/
theorem sparse_coverage_conditional {S A : Type} {past : World → NativeTranscript.Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past)
    (profile : Digest) (view : SingleOpeningChallengeLink.View) (input : InputIndexedOracle.Input)
    (parsed : SingleOpeningChallengeLink.parse input = some view)
    (step : S → OracleMachine.Command S A) (world : World)
    (selected : CausalStreamExposure.firstRead step (past world).run = some input)
    (domainSize : view.column.index.domain.val = 32) (queryCount : view.column.index.count.val = 128)
    (known : Finset (Fin (2^5))) (sparse : known.card ≤ 15) :
    (InputIndexedOracle.law[|{other | (past other).run = (past world).run}])
      {other | SingleOpeningFieldColumnLaw.event profile 0 view 5
        (fun _ draw => ∀ i, draw i ∈ known) other} ≤ (1 : ENNReal)/2^139 := by
  have positive : InputIndexedOracle.law {other | (past other).run = (past world).run} ≠ 0 := by
    rw [ObservationReplay.fiber_eq_assignment replay world]
    exact OraclePosterior.assignment_ne_zero _ _
  let := cond_isProbabilityMeasure (μ := InputIndexedOracle.law) positive
  rw [SingleOpeningFieldColumnLaw.conditional_uniform replay profile 0 view input parsed step world selected 5
    (show view.column.index.domain.val = 2^5 from domainSize)]
  have rate : ((15 : NNReal) / 32)^128 ≤ (1 : NNReal) / 2^139 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have cast := ENNReal.coe_le_coe.mpr rate
  simp only [ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^139 ≠ 0)] at cast
  calc
    _ ≤ ∫⁻ _current, (1 : ENNReal)/2^139 ∂InputIndexedOracle.law[|{other | (past other).run = (past world).run}] := by
      apply lintegral_mono
      intro current
      rw [ColumnOpening.probability_all_draws_in, queryCount]
      change ((known.card : ENNReal) / 32)^128 ≤ _
      exact (pow_le_pow_left₀ zero_le
        (ENNReal.div_le_div_right (show (known.card : ENNReal) ≤ 15 by exact_mod_cast sparse) 32) 128).trans cast
    _ = _ := by simp


/-- The sole receipt from completed key-switch extraction yields the claimed
evaluation of a fitting table, or exposes the draw-size, matrix, or root
exception on that call's recorded history. -/
theorem extraction_receipt_candidate {Memory : Type} (stage : NativeGoldKeySwitchExtraction.Context)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (OracleProgram.run (NativeGoldKeySwitchExtraction.program stage choose memory) world).run.1 =
      .verification work (.done progress))
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ progress.receipts)
    (dummy : Digest) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldKeySwitchExtraction.program stage choose memory) world).run.2.Sublist history)
    (origin : CacheBackedSingleOpening.Origin (receipt.call.context stage.tables stage.fieldFuel receipt.before))
    (framed : SingleOpeningAvailability.Framed (receipt.call.context stage.tables stage.fieldFuel receipt.before))
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy history)) :
    let ctx := receipt.call.context stage.tables stage.fieldFuel receipt.before
    NativeRootFamilyLifetime.Bad dummy history ∨
      ∃ view : View dummy ctx world receipt.work history origin,
        let known := knownAt dummy view.context ctx.root ctx.parameters.code view.log
        let raw := source ctx world receipt.work view.prepared (Frozen dummy view.context receipt.work view.log)
        (Finset.univ.image view.draw).card < ctx.parameters.code.messageBlocks.val ∨
        matrixBad ctx origin.primitive known raw (Weights ctx world receipt.work view.prepared receipt.work.random) ∨
        ∃ selected : known.powersetCard ctx.parameters.code.messageBlocks.val,
          (∀ i row, candidate ctx origin.primitive known raw selected (view.draw i) row = raw (view.draw i) row) ∧
          claimed ctx = matrixEvaluation (left ctx world receipt.work view.prepared) (right ctx world receipt.work view.prepared)
            (RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain ctx.parameters origin.primitive)
              origin.capacity (candidate ctx origin.primitive known raw selected)) := by
  classical
  intro ctx
  obtain ⟨r, receipts, _, checked, sublog⟩ :=
    NativeGoldKeySwitchExtraction.initialized_opening_receipt stage choose memory world work progress executed
  rw [receipts, List.mem_singleton] at member
  subst r
  have accepted : SingleOpeningAvailability.Accepted world history ctx choose stage.workerFuel receipt.memory receipt.work :=
    ⟨framed, receipt.completion, receipt.after, checked.1, checked.2, sublog.trans observed⟩
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy ctx world receipt.work origin history
      choose stage.workerFuel receipt.memory accepted truthful with available | bad
  · let view : View dummy ctx world receipt.work history origin := Classical.choice available
    refine Or.inr ⟨view, ?_⟩
    dsimp only
    by_cases few : (Finset.univ.image view.draw).card < ctx.parameters.code.messageBlocks.val
    · exact Or.inl few
    · apply Or.inr
      apply or_iff_not_imp_left.mpr
      intro separated
      exact accepted_checkpoint_candidate view choose stage.workerFuel receipt.memory accepted truthful safe
        (Nat.le_of_not_gt few) separated
  · exact Or.inl bad

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleCandidateSeparation
