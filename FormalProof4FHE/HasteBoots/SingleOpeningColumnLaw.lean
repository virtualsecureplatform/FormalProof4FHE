module
public import FormalProof4FHE.HasteBoots.SingleOpeningRandomLaw
public import FormalProof4FHE.HasteBoots.NativeIndexFirstReadLaw
public import FormalProof4FHE.HasteBoots.NativeGoldBatchResponseBinding
public import FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
@[expose] public section

/-! Actual single-opening response binding and conditional ordered-column
laws. Native receipt replay pins the parent on the posterior fiber. Cached
coordinates are retained for partial prequeries; first positive read gives the
joint uniform special case. Global early-receipt/first-exposure coverage remains
separate. The single response frame is never replaced with a batch frame. -/
namespace FormalProof4FHE.HasteBoots.SingleOpeningColumnLaw
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldPcsOpening (Opening)
open NativeGoldBlockCode (logSize)
open NativeTranscript (Transcript)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open SingleOpeningSamplingReceipt (Receipt)
open OracleProgram (run)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
noncomputable section

def payload (opening : Opening) : Input := NativeGoldPcsWire.responses opening.test opening.evaluation

def boundInput (parent : Transcript) (label : Input) (domain count : Usize) (opening : Opening) : Input :=
  NativePrequeryIndexLaw.requestInput (NativeGoldPcsWire.bindResponses parent opening.test opening.evaluation) label domain count

theorem boundInput_eq (parent : Transcript) (label : Input) (domain count : Usize) (opening : Opening) :
    boundInput parent label domain count opening = parent.input ++
      TranscriptFrame.encode ⟨1,NativeTranscript.utf8 "mw linear responses",payload opening⟩ ++
      TranscriptFrame.encode ⟨1,NativeTranscript.utf8 "index domain",TranscriptFrame.littleEndian 8 domain.val⟩ ++
      TranscriptFrame.encode ⟨2,label,TranscriptFrame.littleEndian 8 (count.val*8)⟩ := rfl

theorem payload_eq_iff (first second : Opening) : payload first = payload second ↔
    first.test = second.test ∧ first.evaluation = second.evaluation := by
  constructor
  · intro same
    have paired := NativeGoldPcsWire.responseCodec.encode_injective same
    exact Prod.mk.inj paired
  · rintro ⟨test,evaluation⟩
    simp only [payload,test,evaluation]

/-- Complete SHAKE input equality binds the two original raw response rows.
Field equality is insufficient to rewrite this input. -/
theorem boundInput_eq_iff (parent : Transcript) (label : Input) (domain count : Usize) (first second : Opening) :
    boundInput parent label domain count first = boundInput parent label domain count second ↔
      first.test = second.test ∧ first.evaluation = second.evaluation := by
  constructor
  · intro same
    rw [boundInput_eq,boundInput_eq] at same
    have frames := List.append_cancel_left (List.append_cancel_right (List.append_cancel_right same))
    exact (payload_eq_iff first second).mp (NativeGoldBatchResponseBinding.frame_message 1 _ _ _ frames)
  · intro same
    rw [boundInput_eq,boundInput_eq,(payload_eq_iff first second).mpr same]

variable {ctx : Context} {world : World} {work : Prepared} {sample : NativeIndexRequest.Result}

def transcript (receipt : Receipt ctx world work sample) (other : World) : Transcript :=
  NativeGoldPcsWire.bindResponses (receipt.parent other) ctx.opening.test ctx.opening.evaluation

def input (receipt : Receipt ctx world work sample) (other : World) : Input :=
  NativePrequeryIndexLaw.requestInput (transcript receipt other) NativeGoldPcsColumns.label ctx.parameters.code.blocks ctx.parameters.queries

def values (receipt : Receipt ctx world work sample) (other : World) :=
  NativeIndexFirstReadLaw.values (logSize ctx.parameters.code) (transcript receipt other)
    NativeGoldPcsColumns.label ctx.parameters.code.blocks ctx.parameters.queries other

theorem prepared_request (receipt : Receipt ctx world work sample) :
    (run (NativeIndexRequest.request (transcript receipt world) NativeGoldPcsColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample :=
  receipt.column_request

theorem prepared_check (receipt : Receipt ctx world work sample) :
    NativeIndexRequest.check ctx.parameters.code.blocks ctx.parameters.queries = true :=
  NativeIndexRequest.accepted_check _ _ _ _ world sample (prepared_request receipt)

theorem values_original (receipt : Receipt ctx world work sample) :
    values receipt world = NativeGoldPcsDraws.typed (logSize ctx.parameters.code) ctx.parameters.queries.val sample.draws := by
  unfold values NativeIndexFirstReadLaw.values
  rw [prepared_request receipt]
  rfl

/-- The law's vector is the same full ordered result retained by the native
rectangular view, not merely a vector with the same distinct worker indices. -/
theorem values_typed (receipt : Receipt ctx world work sample)
    (draw : Fin ctx.parameters.queries.val → Fin (2^logSize ctx.parameters.code))
    (typed : NativeGoldPcsDraws.typed (logSize ctx.parameters.code) ctx.parameters.queries.val sample.draws = some draw) :
    values receipt world = some draw := by rw [values_original receipt,typed]

theorem response_bound (receipt : Receipt ctx world work sample) (other : World) (opening : Opening) :
    boundInput (receipt.parent other) NativeGoldPcsColumns.label ctx.parameters.code.blocks ctx.parameters.queries opening = input receipt other ↔
      opening.test = ctx.opening.test ∧ opening.evaluation = ctx.opening.evaluation :=
  boundInput_eq_iff _ _ _ _ opening ctx.opening

/-- Exact posterior law after arbitrary partial prequeries. Known byte
coordinates retain their original answers through the common cache mask. -/
theorem conditional_cached {P : Type} (receipt : Receipt ctx world work sample) (origin : CacheBackedSingleOpening.Origin ctx)
    {past : World → NativeTranscript.Execution P} (replay : ObservationReplay.Replayable past)
    (known : NativeFieldReceipt.Known (past world).run.2 receipt.state.phase)
    (event : (Fin ctx.parameters.queries.val → Fin (2^logSize ctx.parameters.code)) → Prop) :
    (law[|{other | (past other).run = (past world).run}]) {other | (values receipt other).elim False event} =
      Pr{let raw ← $ᵗ (Fin (ctx.parameters.queries.val*8) → InputIndexedOracle.Byte)}[
        event (NativeIndexRequest.typedDraws (logSize ctx.parameters.code) ctx.parameters.queries.val
          (CachedOracleResponse.mask (ObservationReplay.footprint (past world).run.2) world
            (CachedOracleResponse.shakeCoordinates (input receipt world) 0 (ctx.parameters.queries.val*8)) raw))] := by
  have power := (NativeGoldBlockCodeMeaning.constructor_log origin.tables origin.request.message origin.request.block origin.request.blowup ctx.parameters.code origin.constructed).2
  have fixed := NativePrequeryIndexLaw.conditional_event replay world (input receipt world) 0 (logSize ctx.parameters.code)
    ctx.parameters.queries.val event
  refine Eq.trans ?_ fixed
  apply NativeShakeProjection.conditional_event_congr replay world
  intro other same
  have parentEq := receipt.parent_on_fiber replay other known same
  change (NativeIndexFirstReadLaw.values _ (transcript receipt other) _ _ _ other).elim False event ↔ _
  rw [show transcript receipt other = transcript receipt world from congrArg
    (fun parent => NativeGoldPcsWire.bindResponses parent ctx.opening.test ctx.opening.evaluation) parentEq,
    NativeIndexFirstReadLaw.values_run _ _ _ _ _ (prepared_check receipt) power other]
  rfl

/-- At the actual next first positive read, all native ordered columns are
jointly uniform. The completed native receipt fixes its world-dependent parent. -/
theorem conditional_uniform {S A : Type} (receipt : Receipt ctx world work sample) (origin : CacheBackedSingleOpening.Origin ctx)
    (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (known : NativeFieldReceipt.Known (past world).run.2 receipt.state.phase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some (input receipt world))
    (event : (Fin ctx.parameters.queries.val → Fin (2^logSize ctx.parameters.code)) → Prop) :
    (law[|{other | (past other).run = (past world).run}]) {other | (values receipt other).elim False event} =
      Pr{let draw ← $ᵗ (Fin ctx.parameters.queries.val → Fin (2^logSize ctx.parameters.code))}[event draw] := by
  have power := (NativeGoldBlockCodeMeaning.constructor_log origin.tables origin.request.message origin.request.block origin.request.blowup ctx.parameters.code origin.constructed).2
  have fixed := NativeIndexFirstReadLaw.conditional_uniform step replay world (logSize ctx.parameters.code)
    (transcript receipt world) NativeGoldPcsColumns.label ctx.parameters.code.blocks ctx.parameters.queries (prepared_check receipt) power selected event
  refine Eq.trans ?_ fixed
  apply NativeShakeProjection.conditional_event_congr replay world
  intro other same
  have parentEq := receipt.parent_on_fiber replay other known same
  change (NativeIndexFirstReadLaw.values _ (transcript receipt other) _ _ _ other).elim False event ↔ _
  simp only [transcript,parentEq]

/-- A sparse checkpoint itself limits acceptance, since the whole
native ordered draw must be recovered. -/
theorem conditional_sparse_availability {S A : Type} (receipt : Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (parentKnown : NativeFieldReceipt.Known (past world).run.2 receipt.state.phase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some (input receipt world))
    (available : Finset (Fin (2 ^ logSize ctx.parameters.code)))
    (domainSize : 2 ^ logSize ctx.parameters.code = 32)
    (queryCount : ctx.parameters.queries.val = 128) (sparse : available.card ≤ 15) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (values receipt other).elim False (fun draw => ∀ index, draw index ∈ available)} ≤
      (1 : ENNReal) / 2^139 := by
  rw [conditional_uniform receipt origin step replay parentKnown selected, ColumnOpening.probability_all_draws_in]
  have domainCard : Fintype.card (Fin (2 ^ logSize ctx.parameters.code)) = 32 :=
    (Fintype.card_fin _).trans domainSize
  rw [domainCard, queryCount]
  have rate : ((15 : NNReal) / 32)^128 ≤ (1 : NNReal) / 2^139 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have cast := ENNReal.coe_le_coe.mpr rate
  simp only [ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^139 ≠ 0)] at cast
  exact (pow_le_pow_left₀ zero_le
    (ENNReal.div_le_div_right (show (available.card : ENNReal) ≤ 15 by exact_mod_cast sparse) 32) 128).trans cast

/-- At the original column first read, condition on the receipt's field
parent and a fixed candidate's available and fitting sets. -/
theorem conditional_fitting_coverage {S A : Type} (receipt : Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (parentKnown : NativeFieldReceipt.Known (past world).run.2 receipt.state.phase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some (input receipt world))
    (available fitting : Finset (Fin (2 ^ logSize ctx.parameters.code)))
    (domainSize : 2 ^ logSize ctx.parameters.code = 32)
    (queryCount : ctx.parameters.queries.val = 128)
    (included : fitting ⊆ available) (enough : 7 ≤ fitting.card)
    (fewNonfitting : (available \ fitting).card ≤ 7) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (values receipt other).elim False (fun draw =>
        (∀ index, draw index ∈ available) ∧ (fitting ∩ Finset.univ.image draw).card < 8)} ≤
      (1 : ENNReal) / 2^133 := by
  rw [conditional_uniform receipt origin step replay parentKnown selected]
  exact BalancedTwoOpeningColumns.final_fitting_available_coverage available fitting
    ((Fintype.card_fin _).trans domainSize) ctx.parameters.queries.val queryCount included enough fewNonfitting

/-- If a bound response differs from the candidate's coded response, a
single differing lane suffices. The fixed response cannot choose the
columns on which it agrees after seeing the ordered draw. -/
theorem conditional_false_response_available {S A Test Symbol : Type} [DecidableEq Symbol]
    (receipt : Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (parentKnown : NativeFieldReceipt.Known (past world).run.2 receipt.state.phase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some (input receipt world))
    (available fitting : Finset (Fin (2 ^ logSize ctx.parameters.code)))
    (domainSize : 2 ^ logSize ctx.parameters.code = 32)
    (queryCount : ctx.parameters.queries.val = 128)
    (fewNonfitting : (available \ fitting).card ≤ 7)
    (C : Set (Fin (2 ^ logSize ctx.parameters.code) → Symbol)) (distance : 25 ≤ Code.minDist C)
    (raw candidate claimed : Test → Fin (2 ^ logSize ctx.parameters.code) → Symbol)
    (candidateC : ∀ test, candidate test ∈ C) (claimedC : ∀ test, claimed test ∈ C)
    (different : ∃ test, candidate test ≠ claimed test)
    (fits : ∀ test pos, pos ∈ fitting → raw test pos = candidate test pos) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (values receipt other).elim False (fun draw =>
        (∀ index, draw index ∈ available) ∧ ∀ test, ColumnOpening.Agrees (raw test) (claimed test) draw)} ≤
      (1 : ENNReal) / 2^152 := by
  rw [conditional_uniform receipt origin step replay parentKnown selected]
  obtain ⟨test, mismatch⟩ := different
  apply (prEvent_mono _ _ (fun draw => (∀ index, draw index ∈ available) ∧
    ColumnOpening.Agrees (raw test) (claimed test) draw)
    (fun _ accepted => ⟨accepted.1, accepted.2 test⟩)).trans
  apply (ColumnOpening.falseResponse_available_bound C available fitting (raw test) (candidate test)
    (claimed test) (candidateC test) (claimedC test) mismatch (fits test) ctx.parameters.queries.val).trans
  have domainCard : Fintype.card (Fin (2 ^ logSize ctx.parameters.code)) = 32 :=
    (Fintype.card_fin _).trans domainSize
  rw [domainCard, queryCount]
  have size : (available \ fitting).card + (32 - Code.minDist C) ≤ 14 := by omega
  have rate : ((14 : NNReal) / 32)^128 ≤ (1 : NNReal) / 2^152 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have cast := ENNReal.coe_le_coe.mpr rate
  simp only [ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^152 ≠ 0)] at cast
  exact (pow_le_pow_left₀ zero_le
    (ENNReal.div_le_div_right (show ((available \ fitting).card + (32 - Code.minDist C) : ℕ) ≤
      (14 : ENNReal) by exact_mod_cast size) (32 : ENNReal)) 128).trans cast

/-- The original structured response lanes and the availability condition
on their one shared ordered sample. -/
def structuredAvailableEvent {dummy : Digest} {history : List NativeTranscript.Observation}
    {origin : CacheBackedSingleOpening.Origin ctx}
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (available : Finset (Fin (2 ^ logSize ctx.parameters.code)))
    (draw : Fin ctx.parameters.queries.val → Fin (2 ^ logSize ctx.parameters.code)) : Prop :=
  let domain := NTTButterfly.domain (logSize ctx.parameters.code)
    (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot) origin.primitive
  let raw := SingleOpeningRectangularChecks.source ctx world work view.prepared
    (SingleOpeningRectangularChecks.Frozen dummy view.context work view.log)
  let left := SingleOpeningRectangularData.left ctx world work view.prepared
  let messages := SingleOpeningRectangularData.messages ctx ctx.opening.evaluation.val
  (∀ index, draw index ∈ available) ∧ ∀ lane,
    ColumnOpening.Agrees (StructuredOpening.combine (RectangularMatrixResponse.weights left lane) raw)
      (RectangularMatrixOpeningKernel.encodeMessages (m := ctx.parameters.code.messageBlocks.val)
        (codeWidth := ctx.parameters.code.blockWidth.val) domain messages lane) draw

set_option maxHeartbeats 600000 in
/-- A wrong native extraction claim relative to a fixed nearby candidate
locates the actual ordered draw inside an event with the conditional bound. -/
theorem accepted_wrong_candidate_bound {S A : Type} {dummy : Digest}
    {history : List NativeTranscript.Observation} (origin : CacheBackedSingleOpening.Origin ctx)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (receipt : Receipt ctx world work view.sample) (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (parentKnown : NativeFieldReceipt.Known (past world).run.2 receipt.state.phase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some (input receipt world))
    (available : Finset (Fin (2 ^ logSize ctx.parameters.code)))
    (allAvailable : ∀ index, view.draw index ∈ available)
    (domainSize : 2 ^ logSize ctx.parameters.code = 32)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (queryCount : ctx.parameters.queries.val = 128)
    (candidate : SingleOpeningRectangularData.Row ctx → Fin ctx.parameters.code.messageBlocks.val →
      Fin ctx.parameters.code.blockWidth.val → NativeFields.Goldilocks) :
    let domain := NTTButterfly.domain (logSize ctx.parameters.code)
      (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot) origin.primitive
    let raw := SingleOpeningRectangularChecks.source ctx world work view.prepared
      (SingleOpeningRectangularChecks.Frozen dummy view.context work view.log)
    let coded := fun pos row => BlockEncoder.encode domain (candidate row) pos
    let fitting := available.filter (fun pos => raw pos = coded pos)
    (available \ fitting).card ≤ 7 →
    SingleOpeningRectangularData.claimed ctx ≠ matrixEvaluation
      (SingleOpeningRectangularData.left ctx world work view.prepared)
      (SingleOpeningRectangularData.right ctx world work view.prepared)
      (RectangularMatrixResponse.extractTable domain origin.capacity coded) →
    (values receipt world).elim False (structuredAvailableEvent view available) ∧
    (law[|{other | (past other).run = (past world).run}])
      {other | (values receipt other).elim False (structuredAvailableEvent view available)} ≤
      (1 : ENNReal) / 2^152 := by
  intro domain raw coded fitting fewNonfitting wrong
  have finiteDomain : Fintype.card (Fin (2 ^ logSize ctx.parameters.code)) = 32 :=
    (Fintype.card_fin _).trans domainSize
  have enough : ctx.parameters.code.messageBlocks.val ≤ Fintype.card (Fin (2 ^ logSize ctx.parameters.code)) := by
    rw [messageSize, finiteDomain]
    decide
  have spec := NativeGoldBlockCode.build_spec origin.tables origin.request.message origin.request.block
    origin.request.blowup ctx.parameters.code origin.constructed
  let : NeZero ctx.parameters.code.messageBlocks.val := ⟨by rw [messageSize]; decide⟩
  let : NeZero ctx.parameters.code.blockWidth.val := ⟨by rw [spec.blockEq]; exact spec.dimensions.2.1⟩
  let C := BlockCode.code domain ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val
  let carrier : Set (Fin (2 ^ logSize ctx.parameters.code) → Fin ctx.parameters.code.blockWidth.val →
      NativeFields.Goldilocks) := C
  have distance : 25 ≤ Code.minDist carrier := by
    have exactDistance := BlockCode.minDist domain ctx.parameters.code.messageBlocks.val
      ctx.parameters.code.blockWidth.val (by rw [messageSize]; decide)
    calc
      25 ≤ Fintype.card (Fin (2 ^ logSize ctx.parameters.code)) - ctx.parameters.code.messageBlocks.val + 1 := by
        rw [finiteDomain, messageSize]
      _ = Code.minDist carrier := exactDistance.symm
  let left := SingleOpeningRectangularData.left ctx world work view.prepared
  let right := SingleOpeningRectangularData.right ctx world work view.prepared
  let messages := SingleOpeningRectangularData.messages ctx ctx.opening.evaluation.val
  let weight := RectangularMatrixResponse.weights left
  let claimed := RectangularMatrixOpeningKernel.encodeMessages (m := ctx.parameters.code.messageBlocks.val)
    (codeWidth := ctx.parameters.code.blockWidth.val) domain messages
  have different : ∃ lane, StructuredOpening.combine (weight lane) coded ≠ claimed lane := by
    by_contra! equal
    apply wrong
    rw [view.finishes]
    exact RectangularMatrixOpeningKernel.finish_eq_of_response_words domain enough origin.capacity candidate left right
      messages (fun lane => (equal lane).symm)
  have candidateC : ∀ lane, StructuredOpening.combine (weight lane) coded ∈ C :=
    fun lane => StructuredOpening.combine_mem C (weight lane) coded
      (fun row => BlockEncoder.encode_mem_code domain (candidate row))
  have claimedC : ∀ lane, claimed lane ∈ C := fun lane => BlockEncoder.encode_mem_code domain (RowLayout.padded (messages lane))
  have fits (lane pos) (member : pos ∈ fitting) :
      StructuredOpening.combine (weight lane) raw pos = StructuredOpening.combine (weight lane) coded pos := by
    have equal := (Finset.mem_filter.mp member).2
    simp only [StructuredOpening.combine, equal]
  constructor
  · rw [values_typed receipt view.draw view.typed]
    exact ⟨allAvailable, view.structuredChecks⟩
  · exact conditional_false_response_available receipt origin step replay parentKnown selected available fitting
      domainSize queryCount fewNonfitting carrier distance
      (fun lane => StructuredOpening.combine (weight lane) raw)
      (fun lane => StructuredOpening.combine (weight lane) coded) claimed candidateC claimedC different fits

/-- Every test/lane uses this one column vector. A single disagreement witness
suffices for the miss bound; no number-of-lanes factor is added. -/
theorem shared_bound {S A Test Symbol : Type} [DecidableEq Symbol] (receipt : Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (known : NativeFieldReceipt.Known (past world).run.2 receipt.state.phase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some (input receipt world))
    (raw claimed : Test → Fin (2^logSize ctx.parameters.code) → Symbol) (distance : ℕ)
    (witness : ∃ test, distance ≤ hammingDist (raw test) (claimed test)) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (values receipt other).elim False (fun draw => ∀ test, ColumnOpening.Agrees (raw test) (claimed test) draw)} ≤
        ColumnOpening.missBound (Fin (2^logSize ctx.parameters.code)) ctx.parameters.queries.val distance := by
  rw [conditional_uniform receipt origin step replay known selected]
  exact ColumnOpening.shared_bound raw claimed ctx.parameters.queries.val distance witness

end
end FormalProof4FHE.HasteBoots.SingleOpeningColumnLaw
