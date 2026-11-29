module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleCandidateSeparation
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputLifetime
public import FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning
@[expose] public section

/-! The nearby decoder reads the immutable final-source checkpoint. Its
coefficients and cube coordinates are independent of the opening query. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputNearDecoder
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativeRootMessage (Digest)
open NativeRootFamilySourceSelection (Log)
open NativeGoldSingleCandidateSeparation (knownAt)
open NativeGoldKeySwitchInputCandidate (Decoder)
open NativeFields (Goldilocks)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

def coefficients (parameters : Parameters Stored) (primitive : GoldCommonSourceTable.Primitive parameters)
    (dummy context root : Digest) (log : Log) :=
  ResponseCoefficients.nearbySource (m := parameters.code.messageBlocks.val)
    (GoldCommonSourceTable.domain parameters primitive)
    (knownAt dummy context root parameters.code log)
    (GoldCommonSourceTable.word parameters dummy context root log) 7

def decoder (parameters : Parameters Stored) (primitive : GoldCommonSourceTable.Primitive parameters)
    (capacity : GoldCommonSourceTable.Capacity parameters) (dummy : Digest)
    (arity back : ℕ) (length : parameters.code.messageLength.val = 2^back)
    (shape : arity = parameters.leftVariables.val + back) : Decoder arity parameters.width.val :=
  fun context root log =>
    match coefficients parameters primitive dummy context root log with
    | none => 0
    | some source =>
      let domain := GoldCommonSourceTable.domain parameters primitive
      let table := RectangularMatrixResponse.extractTable domain capacity
        (fun position row => BlockEncoder.encode domain (source row) position)
      QueryReindex.source shape (QueryRectangularNativeMeaning.source parameters back length table)

abbrev Subset (parameters : Parameters Stored) :=
  (Finset.univ : Finset (Fin (2^NativeGoldBlockCode.logSize parameters.code))).powersetCard
    parameters.code.messageBlocks.val

def subsetWord (parameters : Parameters Stored) (primitive : GoldCommonSourceTable.Primitive parameters)
    (dummy context root : Digest) (log : Log) (selected : Subset parameters) :=
  let domain := GoldCommonSourceTable.domain parameters primitive
  let raw := GoldCommonSourceTable.word parameters dummy context root log
  fun position row => BlockEncoder.encode domain
    (ResponseCoefficients.sourceCandidate domain Finset.univ raw selected row) position

def subsetDecoder (parameters : Parameters Stored) (primitive : GoldCommonSourceTable.Primitive parameters)
    (capacity : GoldCommonSourceTable.Capacity parameters) (dummy : Digest)
    (arity back : ℕ) (length : parameters.code.messageLength.val = 2^back)
    (shape : arity = parameters.leftVariables.val + back) (selected : Subset parameters) :
    Decoder arity parameters.width.val :=
  fun context root log =>
    let domain := GoldCommonSourceTable.domain parameters primitive
    let table := RectangularMatrixResponse.extractTable domain capacity
      (subsetWord parameters primitive dummy context root log selected)
    QueryReindex.source shape (QueryRectangularNativeMeaning.source parameters back length table)

theorem subset_count (parameters : Parameters Stored) (domain : 2^NativeGoldBlockCode.logSize parameters.code = 32)
    (message : parameters.code.messageBlocks.val = 8) :
    Fintype.card (Subset parameters) = 10518300 := by
  rw [Subset, ResponseCoefficients.sourceCandidate_index_card, Finset.card_univ, Fintype.card_fin, domain, message]
  decide +kernel

/-- The interpolation coefficients depend on the selected positions and
their raw values. Enlarging the ambient available set preserves them. -/
theorem enlarge_subset {F Row : Type} [Field F] {N m b : ℕ}
    (domain : Fin N ↪ F) (known : Finset (Fin N))
    (raw : Fin N → Row → Fin b → F) (selected : known.powersetCard m) :
    ∃ full : (Finset.univ : Finset (Fin N)).powersetCard m,
      ResponseCoefficients.sourceCandidate domain Finset.univ raw full =
        ResponseCoefficients.sourceCandidate domain known raw selected := by
  let full : (Finset.univ : Finset (Fin N)).powersetCard m :=
    ⟨selected.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp selected.property).2⟩⟩
  exact ⟨full, rfl⟩

/-- The actual accepted single view agrees with the immutable nearby decoder
when its ordered draw contains at least eight distinct fitting columns. -/
theorem view_matches_or_few {ctx : NativeGoldPcsExecution.Context} {world : InputIndexedOracle.World}
    {work : NativeGoldPcsWorkers.Prepared} {history : List NativeTranscript.Observation}
    {origin : CacheBackedSingleOpening.Origin ctx} {dummy : Digest}
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (arity back : ℕ) (length : ctx.parameters.code.messageLength.val = 2^back)
    (shape : arity = ctx.parameters.leftVariables.val + back)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (actual : ExtensionQuery.Broadcast Goldilocks ctx.parameters.width.val arity)
    (read : NativeGoldCoefficientsQuery.interpret ctx.parameters.width.val arity ⟨ctx.query.models, none⟩ = some actual)
    (coeff : SingleOpeningRectangularData.Row ctx → Fin ctx.parameters.code.messageBlocks.val →
      Fin ctx.parameters.code.blockWidth.val → Goldilocks)
    (nearby : coefficients ctx.parameters origin.primitive dummy view.context ctx.root view.log = some coeff)
    (enough : 14 ≤ (knownAt dummy view.context ctx.root ctx.parameters.code view.log).card) :
    let known := knownAt dummy view.context ctx.root ctx.parameters.code view.log
    let raw := GoldCommonSourceTable.word ctx.parameters dummy view.context ctx.root view.log
    let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
    let fitting := known \ ResponseCoefficients.sourceDiscrepancies domain known raw coeff
    ctx.claimed.val.map NativeFieldRepresentation.goldValue =
        List.ofFn (actual.query.fold (NativeGoldKeySwitchInputCandidate.source
          (decoder ctx.parameters origin.primitive origin.capacity dummy arity back length shape)
          view.context ctx.root history)) ∨
      (fitting ∩ Finset.univ.image view.draw).card < 8 := by
  dsimp only
  have raw := SingleOpeningSelectedWord.prepared_word dummy view.context ctx world work view.prepared origin view.log
  change SingleOpeningRectangularChecks.source ctx world work view.prepared
    (SingleOpeningRectangularChecks.Frozen dummy view.context work view.log) =
    GoldCommonSourceTable.word ctx.parameters dummy view.context ctx.root view.log at raw
  have near := nearby
  unfold coefficients at near
  rw [←raw] at near
  rcases NativeGoldSingleCandidateSeparation.nearby_claim_or_few view messageSize coeff near enough with claim | few
  · left
    have root := (NativeGoldPcsOpeningChecks.prepared_parameters ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query
      ctx.claimed ctx.opening ctx.fieldFuel world work view.prepared).2.2
    have logEq := SourceHistoryOwnerLog.of_snapshot dummy history view.context work.root 0 view.log (view.snapshots 0)
    rw [root] at logEq
    unfold NativeGoldKeySwitchInputCandidate.source decoder
    rw [logEq, nearby]
    have folded := QueryRectangularNativeMeaning.fold_source_arity ctx.parameters ctx.query back actual read length shape
      (RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain ctx.parameters origin.primitive) origin.capacity
        (fun position row => BlockEncoder.encode (GoldCommonSourceTable.domain ctx.parameters origin.primitive) (coeff row) position))
    rw [SingleOpeningFixedResponseData.left_native ctx world work view.prepared,
      SingleOpeningFixedResponseData.right_native ctx world work view.prepared] at folded
    rw [←NativeGoldSingleSourceMeaning.claimed_words ctx world work view.prepared, folded, ←claim]
  · right
    rw [raw] at few
    exact few

/-- Each actual accepted interpolation candidate is represented by one of
the public subset indices, even when the checkpoint lacks a nearby decoder. -/
theorem view_matches_subset {Memory : Type} {ctx : NativeGoldPcsExecution.Context}
    {world : InputIndexedOracle.World} {work : NativeGoldPcsWorkers.Prepared} {history : List NativeTranscript.Observation}
    {origin : CacheBackedSingleOpening.Origin ctx} {dummy : Digest}
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world history ctx choose fuel memory work)
    (truthful : ObservationReplay.Agrees world history)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy history))
    (arity back : ℕ) (length : ctx.parameters.code.messageLength.val = 2^back)
    (shape : arity = ctx.parameters.leftVariables.val + back)
    (actual : ExtensionQuery.Broadcast Goldilocks ctx.parameters.width.val arity)
    (read : NativeGoldCoefficientsQuery.interpret ctx.parameters.width.val arity ⟨ctx.query.models, none⟩ = some actual)
    (enough : ctx.parameters.code.messageBlocks.val ≤ (Finset.univ.image view.draw).card)
    (separated : ¬ NativeGoldSingleCandidateSeparation.matrixBad ctx origin.primitive
      (knownAt dummy view.context ctx.root ctx.parameters.code view.log)
      (SingleOpeningRectangularChecks.source ctx world work view.prepared
        (SingleOpeningRectangularChecks.Frozen dummy view.context work view.log))
      (SingleOpeningRectangularData.Weights ctx world work view.prepared work.random)) :
    ∃ index : Subset ctx.parameters,
      (∀ i row, subsetWord ctx.parameters origin.primitive dummy view.context ctx.root view.log index (view.draw i) row =
        GoldCommonSourceTable.word ctx.parameters dummy view.context ctx.root view.log (view.draw i) row) ∧
      ctx.claimed.val.map NativeFieldRepresentation.goldValue =
      List.ofFn (actual.query.fold (NativeGoldKeySwitchInputCandidate.source
        (subsetDecoder ctx.parameters origin.primitive origin.capacity dummy arity back length shape index)
        view.context ctx.root history)) := by
  obtain ⟨selected, fits, claim⟩ := NativeGoldSingleCandidateSeparation.accepted_checkpoint_candidate view
    choose fuel memory accepted truthful safe enough separated
  have raw := SingleOpeningSelectedWord.prepared_word dummy view.context ctx world work view.prepared origin view.log
  change SingleOpeningRectangularChecks.source ctx world work view.prepared
    (SingleOpeningRectangularChecks.Frozen dummy view.context work view.log) =
    GoldCommonSourceTable.word ctx.parameters dummy view.context ctx.root view.log at raw
  let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
  let word := GoldCommonSourceTable.word ctx.parameters dummy view.context ctx.root view.log
  obtain ⟨index, same⟩ := enlarge_subset domain _ word selected
  have fitted : ∀ i row, subsetWord ctx.parameters origin.primitive dummy view.context ctx.root view.log index (view.draw i) row =
      GoldCommonSourceTable.word ctx.parameters dummy view.context ctx.root view.log (view.draw i) row := by
    unfold NativeGoldSingleCandidateSeparation.candidate at fits
    rw [raw] at fits
    intro i row
    unfold subsetWord
    change BlockEncoder.encode domain (ResponseCoefficients.sourceCandidate domain Finset.univ word index row)
      (view.draw i) = word (view.draw i) row
    rw [same]
    exact fits i row
  refine ⟨index, fitted, ?_⟩
  have root := (NativeGoldPcsOpeningChecks.prepared_parameters ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query
    ctx.claimed ctx.opening ctx.fieldFuel world work view.prepared).2.2
  have logEq := SourceHistoryOwnerLog.of_snapshot dummy history view.context work.root 0 view.log (view.snapshots 0)
  rw [root] at logEq
  have folded := QueryRectangularNativeMeaning.fold_source_arity ctx.parameters ctx.query back actual read length shape
    (RectangularMatrixResponse.extractTable domain origin.capacity
      (fun position row => BlockEncoder.encode domain (ResponseCoefficients.sourceCandidate domain Finset.univ word index row) position))
  rw [SingleOpeningFixedResponseData.left_native ctx world work view.prepared,
    SingleOpeningFixedResponseData.right_native ctx world work view.prepared] at folded
  unfold NativeGoldKeySwitchInputCandidate.source
  rw [logEq]
  change ctx.claimed.val.map NativeFieldRepresentation.goldValue = List.ofFn
    (actual.query.fold (QueryReindex.source shape (QueryRectangularNativeMeaning.source ctx.parameters back length
      (RectangularMatrixResponse.extractTable domain origin.capacity
        (fun position row => BlockEncoder.encode domain (ResponseCoefficients.sourceCandidate domain Finset.univ word index row) position)))))
  rw [←NativeGoldSingleSourceMeaning.claimed_words ctx world work view.prepared, folded]
  unfold NativeGoldSingleCandidateSeparation.candidate at claim
  rw [raw] at claim
  rw [same]
  exact congrArg List.ofFn claim


open MeasureTheory InputIndexedOracle OracleProgram in
/-- Charging all eight-column subsets of the exact 32-column geometry
costs at most (2^{-220}) per original observation. -/
theorem subset_lifetime_bound {A Memory : Type} (program : Program A)
    (parameters : Parameters Stored) (primitive : GoldCommonSourceTable.Primitive parameters)
    (capacity : GoldCommonSourceTable.Capacity parameters) (dummy : Digest)
    (arity back : ℕ) (length : parameters.code.messageLength.val = 2^back)
    (shape : arity = parameters.leftVariables.val + back)
    (domain : 2^NativeGoldBlockCode.logSize parameters.code = 32)
    (message : parameters.code.messageBlocks.val = 8) (width : parameters.width.val = 4) :
    let decoders := subsetDecoder parameters primitive capacity dummy arity back length shape
    law {world | (∃ index position, NativeGoldKeySwitchInputLifetime.Event (Memory := Memory)
        program parameters.width (decoders index) dummy position world) ∨
      ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world} ≤
      ((∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ world, ProgramReceiptCoverage.totalCharge program world ∂law) +
        ∫⁻ world, ProgramReceiptCollision.totalCharge program world ∂law := by
  dsimp only
  apply (NativeGoldKeySwitchInputLifetime.finite_family_bound program parameters.width width
    (subsetDecoder parameters primitive capacity dummy arity back length shape) dummy).trans
  apply add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [subset_count parameters domain message, ←lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono
  intro world
  dsimp only
  rw [mul_left_comm]
  have finite : (10518300 : NNReal) * (1 / 2^244) ≤ 1 / 2^220 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have cast := ENNReal.coe_le_coe.mpr finite
  push_cast [ENNReal.coe_div] at cast
  exact mul_le_mul' le_rfl (by simpa only [Nat.cast_ofNat] using cast)


end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputNearDecoder
