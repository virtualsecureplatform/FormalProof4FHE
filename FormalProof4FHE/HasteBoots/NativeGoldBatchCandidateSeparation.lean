module

public import FormalProof4FHE.HasteBoots.NativeGoldBatchFieldProximity
public import FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
public import FormalProof4FHE.HasteBoots.ProgramObservationClock
public import FormalProof4FHE.HasteBoots.ProgramContinuationPrefix
public import FormalProof4FHE.HasteBoots.NativeGoldBatchParsedDraws
public import FormalProof4FHE.HasteBoots.NativeGoldBatchChallengeHistory

@[expose] public section

/-! The batch field request selects the source root and the pre-read payload
checkpoint. The entire interpolation family is fixed by that checkpoint. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldBatchCandidateSeparation

open NativeGoldBatchPcsProgram (Context)
open NativeGoldBatchRectangularWeights (Row)
open NativeGoldBatchFieldInputView (View)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation Execution)
open NativeIndexExposureRisk (Packet)
open InputIndexedOracle (World law)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- The exact known-column set indexed by original code positions. -/
def knownAt (dummy context root : Digest) (code : NativeGoldBlockCode.Stored)
    (log : NativeRootFamilySourceSelection.Log) : Finset (Fin (2 ^ NativeGoldBlockCode.logSize code)) :=
  let tag : NativeMerkleShapeFamily.Tag :=
    (context, Fin.ofNat 64 (NativeGoldBlockCode.logSize code))
  Finset.univ.filter fun pos =>
    (NativeGoldRawAvailability.frozenPayload dummy NativeMerkleShapeFamily.height tag
      ⟨root, log⟩ (Fin.ofNat _ pos.val)).isSome

def known (dummy : Digest) (ctx : Context) (history : List Observation) (field : View) :
    Finset (Fin (2 ^ NativeGoldBlockCode.logSize ctx.parameters.code)) :=
  knownAt dummy field.data.context field.data.root ctx.parameters.code
    (NativeGoldBatchSelectedSource.log dummy history field)

/-- The nearby coefficient table, when one exists, is selected from the
same pre-matrix checkpoint as the complete candidate family. -/
def nearby (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (before : List Observation) (field : View) :
    Option (Row ctx → Fin ctx.parameters.code.messageBlocks.val → Fin ctx.parameters.code.blockWidth.val → Goldilocks) :=
  ResponseCoefficients.nearbySource (NativeGoldBatchResponseMeaning.Domain ctx primitive)
    (known dummy ctx before field) (NativeGoldBatchSelectedWord.selected dummy before field ctx) 7

/-- On a final-source checkpoint with at least 22 recovered columns,
any batch candidate with at most seven discrepancies is exactly the
table fixed before the original matrix draw. -/
theorem nearby_eq_candidate (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (before : List Observation) (field : View)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (enough : 22 ≤ (known dummy ctx before field).card)
    (selected : (known dummy ctx before field).powersetCard ctx.parameters.code.messageBlocks.val) :
    let domain := NativeGoldBatchResponseMeaning.Domain ctx primitive
    let raw := NativeGoldBatchSelectedWord.selected dummy before field ctx
    let available := known dummy ctx before field
    let candidate := ResponseCoefficients.sourceCandidate domain available raw selected
    (ResponseCoefficients.sourceDiscrepancies domain available raw candidate).card ≤ 7 →
    nearby dummy ctx primitive before field = some candidate := by
  intro domain raw available candidate near
  apply ResponseCoefficients.nearbySource_eq_some domain available raw 7 candidate near
  rw [messageSize]
  exact enough

set_option maxHeartbeats 600000 in
/-- Every occurrence in the accepted batch's ordered draw vector has a
payload in the checkpoint used by the candidate-separation event. -/
theorem accepted_draws_known {Memory : Type} (dummy : Digest) (ctx : Context) (world : World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (before after : List Observation) (field : View)
    (parsed : NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase work).pending.input = some field)
    (offset : ℕ) (values : InputIndexedOracle.Input) (positive : values ≠ [])
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world
      (before ++ .output (NativeGoldBatchRandomLaw.phase work).pending.input offset values :: after)
      ctx choose fuel memory work)
    (truthful : ObservationReplay.Agrees world
      (before ++ .output (NativeGoldBatchRandomLaw.phase work).pending.input offset values :: after))
    (noDisagreement : ¬CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding
      dummy NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy
        (before ++ .output (NativeGoldBatchRandomLaw.phase work).pending.input offset values :: after)))
    (draw : Fin ctx.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize ctx.parameters.code))
    (ordered : (List.ofFn draw).map Fin.val = work.sample.draws) :
    ∀ i, draw i ∈ known dummy ctx before field := by
  let history := before ++ .output (NativeGoldBatchRandomLaw.phase work).pending.input offset values :: after
  let state := NativeGoldBatchFamilyAvailability.reconstructed dummy history
  obtain ⟨requests, _, computed, snapshots, _⟩ := NativeGoldBatchSelectedSource.accepted_selected
    dummy ctx world work choose fuel memory before after field parsed offset values positive
      accepted truthful noDisagreement
  obtain ⟨⟨frames, parent, valid, fits⟩, completion, next, executed, status, observed⟩ := accepted
  have prepared := (NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed).prepared
  obtain ⟨_, _, _, native⟩ :=
    NativeGoldBatchFieldExposure.prepared_phase ctx world work prepared frames parent valid fits
  have rootEq : field.data.root = work.root := by
    rw [Option.some.inj (parsed.symm.trans native)]
    exact (NativeGoldBatchPcsProgram.prepared_binding ctx world work prepared).1.symm
  let tag := NativeMerkleShapeFamily.tag field.data.context work
  have tagEq := NativeGoldBatchSelectedWord.prepared_tag field.data.context ctx world work prepared
    tables message block blowup constructed
  let log := NativeGoldBatchSelectedSource.log dummy before field
  let height := NativeMerkleShapeFamily.height
  let encoding := NativeGoldColumnAuthentication.encoding
  have noFailure : ¬ParallelColumnAvailability.Failure encoding dummy height (requests.map Prod.snd) state :=
    fun failure => noDisagreement (ParallelColumnAvailability.failure_implies_disagreement encoding dummy height _ _ failure)
  have spec := NativeGoldBatchRawRequests.prepare_spec height tag work requests computed
  have replays := NativeGoldBatchFamilyRequests.accepted_replays field.data.context ctx choose fuel memory world
    work completion executed next status requests computed history truthful observed
  intro i
  obtain ⟨entry, member, samePosition⟩ := NativeGoldBatchDraws.draw_request ctx world work prepared
    field.data.context requests computed draw ordered i
  obtain ⟨inside, leaf, siblings, _, sameRequest⟩ := NativeGoldRawRequests.fromJob_spec height
    tag work.root entry.1 entry.2 (spec.2 entry member)
  have checkpoint : ⟨entry.2.tag, ⟨entry.2.root, log⟩⟩ ∈ state.checkpoints.checkpoints := by
    rw [sameRequest]
    exact snapshots tag.2
  have replayed : ParallelColumnAvailability.Replays encoding height entry.2 state.hash.cache := by
    change ParallelColumnAvailability.Replays encoding height entry.2
      (NativeGoldBatchFamilyAvailability.reconstructed dummy history).hash.cache
    rw [NativeGoldBatchFamilyAvailability.reconstructed_hash]
    exact (replays entry member).1
  have recovered := NativeGoldRawAvailability.frozenPayload_of_no_failure dummy height
    (requests.map Prod.snd) entry.2 (List.mem_map.mpr ⟨entry, member, rfl⟩)
    state replayed ⟨entry.2.root, log⟩ checkpoint rfl noFailure
  have sameFin : Fin.ofNat (2 ^ height entry.2.tag) (draw i).val = entry.2.position := by
    apply Fin.ext
    rw [← samePosition]
    exact Nat.mod_eq_of_lt entry.2.position.isLt
  rw [← sameFin, sameRequest] at recovered
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change (NativeGoldRawAvailability.frozenPayload dummy height
    (field.data.context, Fin.ofNat 64 (NativeGoldBlockCode.logSize ctx.parameters.code))
    ⟨field.data.root, log⟩ (Fin.ofNat _ (draw i).val)).isSome = true
  rw [rootEq]
  change NativeGoldRawAvailability.frozenPayload dummy height tag ⟨work.root, log⟩
    (Fin.ofNat _ (draw i).val) = some entry.1.column.values at recovered
  let present (t : NativeMerkleShapeFamily.Tag) :=
    (NativeGoldRawAvailability.frozenPayload dummy height t ⟨work.root, log⟩
      (Fin.ofNat _ (draw i).val)).isSome
  have found : present tag = true := by
    change (NativeGoldRawAvailability.frozenPayload dummy height tag ⟨work.root, log⟩
      (Fin.ofNat _ (draw i).val)).isSome = true
    rw [recovered]
    rfl
  exact (congrArg present tagEq).symm.trans found

def matrixBad (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (history : List Observation) (field : View)
    (matrix : Fin ctx.parameters.width.val → Row ctx → Goldilocks) : Prop :=
  let raw := NativeGoldBatchSelectedWord.selected dummy history field ctx
  let available := known dummy ctx history field
  let domain := NativeGoldBatchResponseMeaning.Domain ctx primitive
  let candidate (selected : available.powersetCard ctx.parameters.code.messageBlocks.val) pos row :=
    BlockEncoder.encode domain (ResponseCoefficients.sourceCandidate domain available raw selected row) pos
  ∃ selected position, candidate selected position ≠ raw position ∧
    ∀ lane, StructuredOpening.combine (matrix lane) (candidate selected) position =
      StructuredOpening.combine (matrix lane) raw position

/-- Outside the separation event, a message-length subset of accepted
batch columns determines a source fitting every accepted sampled column. -/
theorem accepted_draws_fit_candidate (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (before : List Observation) (field : View)
    (matrix : Fin ctx.parameters.width.val → Row ctx → Goldilocks)
    {size : ℕ} (messages : Fin ctx.parameters.width.val → Fin size → Goldilocks)
    (draw : Fin ctx.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize ctx.parameters.code))
    (available : ∀ i, draw i ∈ known dummy ctx before field)
    (enough : ctx.parameters.code.messageBlocks.val ≤ (Finset.univ.image draw).card)
    (checks : RectangularMatrixOpeningKernel.Checks (m := ctx.parameters.code.messageBlocks.val)
      (NativeGoldBatchResponseMeaning.Domain ctx primitive)
      (NativeGoldBatchSelectedWord.selected dummy before field ctx) matrix messages draw)
    (separated : ¬matrixBad dummy ctx primitive before field matrix) :
    ∃ selected : (known dummy ctx before field).powersetCard ctx.parameters.code.messageBlocks.val,
      ∀ i row, BlockEncoder.encode (NativeGoldBatchResponseMeaning.Domain ctx primitive)
        (ResponseCoefficients.sourceCandidate (NativeGoldBatchResponseMeaning.Domain ctx primitive)
          (known dummy ctx before field) (NativeGoldBatchSelectedWord.selected dummy before field ctx) selected row)
        (draw i) = NativeGoldBatchSelectedWord.selected dummy before field ctx (draw i) row := by
  obtain ⟨subset, within, count⟩ := Finset.exists_subset_card_eq enough
  let selected : (known dummy ctx before field).powersetCard ctx.parameters.code.messageBlocks.val :=
    ⟨subset, Finset.mem_powersetCard.mpr ⟨fun pos member => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (within member)
      exact available i, count⟩⟩
  have covers (pos) (member : pos ∈ selected.val) : ∃ i, draw i = pos := by
    obtain ⟨i, _, equal⟩ := Finset.mem_image.mp (within member)
    exact ⟨i, equal⟩
  refine ⟨selected, fun i =>
    RectangularMatrixOpeningKernel.sampled_columns_fit_of_separating_weights
      (NativeGoldBatchResponseMeaning.Domain ctx primitive) (known dummy ctx before field)
      (NativeGoldBatchSelectedWord.selected dummy before field ctx) selected matrix messages draw
      covers checks (fun pos _ ⟨row, differs⟩ => ?_) i (available i)⟩
  by_contra! allEqual
  exact separated ⟨selected, pos, fun equal => differs (congrFun equal row), allEqual⟩

def bad (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (history : List Observation) (field : View) (vector : Fin field.count.val → Goldilocks) : Prop :=
  if same : field.count.val = NativeGoldBatchFieldMatrix.count ctx then
    matrixBad dummy ctx primitive history field (NativeGoldBatchFieldMatrix.reshape ctx field.count.val same vector)
  else False

theorem uniform_bound (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (history : List Observation) (field : View)
    (domainSize : 2 ^ NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (width : ctx.parameters.width.val = 4) :
    Pr{let vector ← $ᵗ (Fin field.count.val → Goldilocks)}[bad dummy ctx primitive history field vector] ≤
      (1 : ENNReal) / 2^227 := by
  by_cases same : field.count.val = NativeGoldBatchFieldMatrix.count ctx
  · let available := known dummy ctx history field
    let raw := NativeGoldBatchSelectedWord.selected dummy history field ctx
    let domain := NativeGoldBatchResponseMeaning.Domain ctx primitive
    let candidate (selected : available.powersetCard ctx.parameters.code.messageBlocks.val) pos row :=
      BlockEncoder.encode domain (ResponseCoefficients.sourceCandidate domain available raw selected row) pos
    have law := NativeGoldBatchFieldMatrix.uniform_reshape ctx field.count.val same
      (matrixBad dummy ctx primitive history field)
    have equal := prEvent_congr ($ᵗ (Fin field.count.val → Goldilocks))
      (bad dummy ctx primitive history field)
      (fun vector => matrixBad dummy ctx primitive history field
        (NativeGoldBatchFieldMatrix.reshape ctx field.count.val same vector))
      (fun vector => by simp only [bad, same, dite_true])
    rw [equal, law]
    have bound := RectangularMatrixOpeningKernel.uniform_weights_miss_some_candidate_column
      ctx.parameters.width.val raw candidate
    change Pr{let matrix ← $ᵗ (Fin ctx.parameters.width.val → Row ctx → Goldilocks)}[
      matrixBad dummy ctx primitive history field matrix] ≤ _ at bound
    refine bound.trans ?_
    have positions : Fintype.card (Fin (2 ^ NativeGoldBlockCode.logSize ctx.parameters.code)) = 32 :=
      (Fintype.card_fin _).trans domainSize
    rw [ResponseCoefficients.sourceCandidate_index_card, positions, messageSize, width]
    have availableBound : available.card ≤ 32 := by
      simpa only [Fintype.card_fin, domainSize] using Finset.card_le_univ available
    have count : ((available.card.choose 8 * 32 : ℕ) : ENNReal) ≤
        ((Nat.choose 32 8 * 32 : ℕ) : ENNReal) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right 32 (Nat.choose_le_choose 8 availableBound))
    have rate := ENNReal.coe_le_coe.mpr BalancedTwoOpeningColumns.final_candidate_weight_rate
    push_cast [ENNReal.coe_div] at rate
    exact (mul_le_mul' count le_rfl).trans (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using rate)
  · have zero := (SampleableType.prEvent_uniformSample_eq_zero_iff
      (bad dummy ctx primitive history field)).mpr (fun _ => by simp [bad, same])
    rw [zero]
    exact zero_le

/-- A completed matrix exhibiting a separation failure supplies the
corresponding bad event at its selected original first read. -/
theorem event_of_matrix {S A : Type} (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (profile : Digest) (step : S → OracleMachine.Command S A) (packet : Packet S A)
    (world : World) (field : View) (selected : NativeGoldBatchFieldExposure.select step packet = some field)
    (same : field.count.val = NativeGoldBatchFieldMatrix.count ctx)
    (fuel : ℕ) (vector : Fin field.count.val → Goldilocks)
    (completed : NativeFieldVectorLaw.values NativeFields.goldilocksModulus fuel field.count.val
      (field.phase profile) world = some vector)
    (failure : matrixBad dummy ctx primitive packet.2 field
      (NativeGoldBatchFieldMatrix.reshape ctx field.count.val same vector)) :
    NativeGoldBatchFieldExposure.event profile step
      (fun old field => bad dummy ctx primitive old.2 field) packet world := by
  rw [NativeGoldBatchFieldExposure.event, selected]
  exact ⟨fuel, by simpa only [completed, Option.elim_some, bad, same, dite_true] using failure⟩

theorem conditional_bound {S A : Type} (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (profile : Digest) (step : S → OracleMachine.Command S A)
    {past : World → Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past) (world : World)
    (domainSize : 2 ^ NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (width : ctx.parameters.width.val = 4) :
    (law[|{other | (past other).run = (past world).run}])
      {other | NativeGoldBatchFieldExposure.event profile step
        (fun old field => bad dummy ctx primitive old.2 field) (past other).run other} ≤
      (1 : ENNReal) / 2^227 := by
  apply (NativeGoldBatchFieldExposure.conditional_event_le profile step
    (fun old field => bad dummy ctx primitive old.2 field) replay world).trans
  unfold NativeGoldBatchFieldExposure.risk
  split
  · exact zero_le
  · exact uniform_bound dummy ctx primitive _ _ domainSize messageSize width

/-- An original first positive batch field read exhibits a failure of
separation somewhere in the complete execution. -/
def failure {A : Type} (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (profile : Digest) (program : OracleProgram.Program A) (world : World) : Prop :=
  ∃ position, NativeGoldBatchFieldExposure.event profile OracleProgramMachine.step
    (fun old field => bad dummy ctx primitive old.2 field) (OracleProgram.runPrefix position program world).run world

set_option maxHeartbeats 600000 in
/-- The completed native preparation supplies the exact coefficient sample
for the separation event at the original input's first positive read. -/
theorem prepared_matrix_failure {A : Type} (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (program : OracleProgram.Program A) (world : World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (frames : List TranscriptFrame.Frame) (parent : ctx.parent.input = TranscriptFrame.encodeMany frames)
    (valid : ∀ frame ∈ frames, TranscriptFrame.Valid frame)
    (fits : 128 + (NativeGoldBatchBinding.queriesCodec.encode ctx.queries).length +
      (NativeGoldBatchBinding.valuesCodec.encode ctx.values).length < TranscriptFrame.lengthLimit)
    (field : View)
    (parsed : NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase work).pending.input = some field)
    (first : ProgramFirstStreamRead.First program world (NativeGoldBatchRandomLaw.phase work).pending.input)
    (matrixFailure : matrixBad dummy ctx primitive (OracleProgram.runPrefix first.position program world).run.2
      field (NativeGoldBatchRecoveredMatrix.random ctx work.state)) :
    failure dummy ctx primitive ctx.parent.profile program world := by
  obtain ⟨context, _, phase, origin⟩ :=
    NativeGoldBatchFieldExposure.prepared_phase ctx world work prepared frames parent valid fits
  have fieldEq := Option.some.inj (parsed.symm.trans origin)
  subst field
  let field : View := ⟨frames, ⟨context, ctx.root, ctx.queries, ctx.values⟩, work.geometry.randomCount⟩
  have geometry := NativeBrakedownParameters.build_spec NativeGoldBlockCode.description ctx.parameters work.geometry
    (NativeGoldBatchResponseMeaning.prepared_geometry ctx world work prepared)
  have count : field.count.val = NativeGoldBatchFieldMatrix.count ctx := by
    change work.geometry.randomCount.val = _
    rw [geometry.computed]
    rfl
  let vector : Fin field.count.val → Goldilocks := fun i => (work.state.values[i.val]?.getD 0 : ℕ)
  have sampled : NativeFieldVectorLaw.values NativeFields.goldilocksModulus ctx.fieldFuel field.count.val
      (field.phase ctx.parent.profile) world = some vector := by
    rw [phase]
    exact NativeGoldBatchRandomLaw.prepared_values ctx world work prepared
  have complete := NativeGoldBatchRecoveredCollector.prepared_complete ctx world work prepared
  have reshaped : NativeGoldBatchFieldMatrix.reshape ctx field.count.val count vector =
      NativeGoldBatchRecoveredMatrix.random ctx work.state := by
    have projected := NativeGoldBatchFieldMatrix.project_random ctx field.count.val count work.state complete
    simp only [NativeFieldVectorValues.project, complete, ite_true, Nat.zero_add, Option.map_some] at projected
    exact Option.some.inj projected
  let packet := (OracleProgram.runPrefix first.position program world).run
  have selected : NativeGoldBatchFieldExposure.select OracleProgramMachine.step packet = some field := by
    unfold NativeGoldBatchFieldExposure.select
    rw [first.selected]
    exact origin
  refine ⟨first.position, event_of_matrix dummy ctx primitive ctx.parent.profile OracleProgramMachine.step
    packet world field selected count ctx.fieldFuel vector sampled ?_⟩
  rwa [reshaped]

/-- Charge the whole native program once per original observation, with
zero risk at positions that do not select an eligible field first read. -/
theorem failure_le_expected_observations {A : Type} (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (profile : Digest) (program : OracleProgram.Program A)
    (domainSize : 2 ^ NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (width : ctx.parameters.width.val = 4) :
    law {world | failure dummy ctx primitive profile program world} ≤
      ∫⁻ world, ((OracleProgram.run program world).run.2.length : ENNReal) * (1 / 2^227) ∂law := by
  let predicate (old : Packet (OracleProgram.Program A) A) (field : View) :=
    bad dummy ctx primitive old.2 field
  let risk := NativeGoldBatchFieldExposure.risk OracleProgramMachine.step predicate
  let cap : ENNReal := 1 / 2^227
  have upper (packet : Packet (OracleProgram.Program A) A) : risk packet ≤ cap := by
    unfold risk NativeGoldBatchFieldExposure.risk
    split
    · exact zero_le
    · exact uniform_bound dummy ctx primitive _ _ domainSize messageSize width
  have absent (packet : Packet (OracleProgram.Program A) A)
      (none : CausalSeedExposure.request OracleProgramMachine.step packet.1 = none) :
      risk packet = 0 := by
    simp only [risk, NativeGoldBatchFieldExposure.risk, NativeGoldBatchFieldExposure.select,
      CausalStreamExposure.firstRead, none, Option.bind_none]
  have union : {world | failure dummy ctx primitive profile program world} =
      ⋃ position : ℕ, {world | NativeGoldBatchFieldExposure.event profile OracleProgramMachine.step
        predicate (OracleProgram.runPrefix position program world).run world} := by
    ext world
    simp only [failure, Set.mem_ofPred_eq, Set.mem_iUnion, predicate]
  rw [union]
  calc
    _ ≤ ∑' position : ℕ, law {world | NativeGoldBatchFieldExposure.event profile OracleProgramMachine.step
        predicate (OracleProgram.runPrefix position program world).run world} := measure_iUnion_le _
    _ ≤ ∑' position : ℕ, ∫⁻ world, risk (OracleProgram.runPrefix position program world).run ∂law :=
      ENNReal.tsum_le_tsum (fun position =>
        NativeGoldBatchFieldExposure.averaged_event_le profile OracleProgramMachine.step predicate
          (OracleProgram.prefix_replay position program))
    _ = ∫⁻ world, ∑' position : ℕ, risk (OracleProgram.runPrefix position program world).run ∂law := by
      symm
      exact lintegral_tsum (fun position =>
        (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) risk).aemeasurable)
    _ ≤ _ := lintegral_mono (fun world => ProgramObservationClock.score_sum program world risk cap upper absent)

/-- Every original observation in a finite private-coin interpreter prefix
is paid for by that interpreter's lifetime work counter. -/
theorem private_prefix_failure_le_work (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (profile : Digest) (code : List PrivateCoinByteMachine.Instruction) (publicData : InputIndexedOracle.Input)
    (tape : PrivateCoinReplay.Tape) (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input) (fuel : ℕ)
    (domainSize : 2 ^ NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (width : ctx.parameters.width.val = 4) :
    let initial := PrivateCoinByteMachine.initialise code privateData
    let program := PrivateCoinByteMachine.take code publicData tape fuel initial
    law {world | failure dummy ctx primitive profile program world} ≤
      PrivateCoinByteFixed.expectedWork code publicData tape privateData * (1 / 2^227) := by
  intro initial program
  apply (failure_le_expected_observations dummy ctx primitive profile program domainSize messageSize width).trans
  calc
    _ ≤ ∫⁻ world, PrivateCoinByteFixed.lifetimeWork code publicData tape privateData world * (1 / 2^227) ∂law := by
      apply lintegral_mono
      intro world
      apply mul_le_mul' _ le_rfl
      exact (Nat.cast_le.mpr (PrivateCoinByteLogWork.log_le_work code publicData tape fuel initial world)).trans
        (le_iSup (fun steps => PrivateCoinByteWork.prefixWork code publicData privateData steps (tape, world)) fuel)
    _ = _ := lintegral_mul_const _ (PrivateCoinByteFixed.lifetimeWork_measurable code publicData tape privateData)

/-- Appending the original interpreter continuation retains prior
separation failures at their original observation indices. -/
theorem failure_bind {A B : Type} (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (profile : Digest) (program : OracleProgram.Program A) (next : A → OracleProgram.Program B) (world : World)
    (hit : failure dummy ctx primitive profile program world) :
    failure dummy ctx primitive profile (OracleProgram.bind program next) world := by
  obtain ⟨position, hit⟩ := hit
  let old := (OracleProgram.runPrefix position program world).run
  let extended := (OracleProgram.runPrefix position (OracleProgram.bind program next) world).run
  rcases active : old.1 with tail | done
  · have same := ProgramContinuationPrefix.active_bind program next position world tail active
    change extended = (.inl (OracleProgram.bind tail next), old.2) at same
    have logEq := congrArg Prod.snd same
    have selected : NativeGoldBatchFieldExposure.select OracleProgramMachine.step extended =
        NativeGoldBatchFieldExposure.select OracleProgramMachine.step old := by
      unfold NativeGoldBatchFieldExposure.select CausalStreamExposure.firstRead
      rw [same]
      simp only [active]
      cases tail <;> try rfl
      exfalso
      change NativeGoldBatchFieldExposure.event profile OracleProgramMachine.step
        (fun packet field => bad dummy ctx primitive packet.2 field) old world at hit
      simp only [NativeGoldBatchFieldExposure.event, NativeGoldBatchFieldExposure.select,
        CausalStreamExposure.firstRead, active, CausalSeedExposure.request,
        OracleProgramMachine.step, Option.bind_none] at hit
    refine ⟨position, ?_⟩
    change NativeGoldBatchFieldExposure.event profile OracleProgramMachine.step
      (fun packet field => bad dummy ctx primitive packet.2 field) extended world
    change NativeGoldBatchFieldExposure.event profile OracleProgramMachine.step
      (fun packet field => bad dummy ctx primitive packet.2 field) old world at hit
    simpa only [NativeGoldBatchFieldExposure.event, selected, logEq] using hit
  · change NativeGoldBatchFieldExposure.event profile OracleProgramMachine.step
      (fun packet field => bad dummy ctx primitive packet.2 field) old world at hit
    simp only [NativeGoldBatchFieldExposure.event, NativeGoldBatchFieldExposure.select,
      CausalStreamExposure.firstRead, active, CausalSeedExposure.request, Option.bind_none] at hit

/-- The private-coin interpreter can run for arbitrary fuel. Its growing
event union inherits the same expected work bound without a fuel factor. -/
theorem private_failure_le_work (dummy : Digest) (ctx : Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (profile : Digest) (code : List PrivateCoinByteMachine.Instruction) (publicData : InputIndexedOracle.Input)
    (tape : PrivateCoinReplay.Tape) (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input)
    (domainSize : 2 ^ NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messageSize : ctx.parameters.code.messageBlocks.val = 8)
    (width : ctx.parameters.width.val = 4) :
    law {world | ∃ fuel, failure dummy ctx primitive profile
      (PrivateCoinByteMachine.take code publicData tape fuel (PrivateCoinByteMachine.initialise code privateData)) world} ≤
      PrivateCoinByteFixed.expectedWork code publicData tape privateData * (1 / 2^227) := by
  let events := fun fuel => {world | failure dummy ctx primitive profile
    (PrivateCoinByteMachine.take code publicData tape fuel (PrivateCoinByteMachine.initialise code privateData)) world}
  have growing : Monotone events := by
    intro small large ordered world hit
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    change failure dummy ctx primitive profile
      (PrivateCoinByteMachine.take code publicData tape (small + extra)
        (PrivateCoinByteMachine.initialise code privateData)) world
    rw [PrivateCoinByteMachine.take_resume]
    exact failure_bind dummy ctx primitive profile _ _ world hit
  have union : {world | ∃ fuel, failure dummy ctx primitive profile
      (PrivateCoinByteMachine.take code publicData tape fuel (PrivateCoinByteMachine.initialise code privateData)) world} =
      ⋃ fuel, events fuel := by
    ext world
    simp only [events, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [union, growing.measure_iUnion]
  exact iSup_le (fun fuel => private_prefix_failure_le_work dummy ctx primitive profile code publicData tape
    privateData fuel domainSize messageSize width)

namespace SmallSample

/-- Eligibility is decided from the original next positive read. -/
def select {S A : Type} (bits : ℕ) (step : S → OracleMachine.Command S A) (packet : Packet S A) :
    Option NativeGoldBatchChallengeLink.View := do
  let input ← CausalStreamExposure.firstRead step packet
  let decoded ← NativeGoldBatchChallengeLink.parse input
  if decoded.column.index.label = NativeGoldBatchColumns.label ∧
      decoded.column.index.domain.val = 2^bits ∧ decoded.column.index.count.val = 128 then
    some decoded
  else none

def event {S A : Type} (bits : ℕ) (profile : Digest) (step : S → OracleMachine.Command S A)
    (packet : Packet S A) (world : World) : Prop :=
  match select bits step packet with
  | none => False
  | some decoded =>
    NativeGoldBatchFieldColumnLaw.event profile 0 decoded bits
      (fun _ draw => (Finset.univ.image draw).card < 8) world

/-- The bound applies at the original column first read, including when
the field collector's receipt has not been observed yet. -/
theorem conditional_bound {S A : Type} (bits : ℕ) (domainSize : 2^bits = 32)
    (profile : Digest) (step : S → OracleMachine.Command S A)
    {past : World → Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past) (world : World) :
    (law[|{other | (past other).run = (past world).run}])
      {other | event bits profile step (past other).run other} ≤ (1 : ENNReal) / 2^258 := by
  calc
    _ = (law[|{other | (past other).run = (past world).run}])
      {other | event bits profile step (past world).run other} := by
        apply NativeShakeProjection.conditional_event_congr replay world
        intro other same
        rw [same]
    _ ≤ _ := by
      cases chosen : select bits step (past world).run with
      | none => simp only [event, chosen, Set.ofPred_false, measure_empty, zero_le]
      | some decoded =>
        have picked := chosen
        unfold select at picked
        obtain ⟨input, first, picked⟩ := Option.bind_eq_some_iff.mp picked
        obtain ⟨v, parsed, picked⟩ := Option.bind_eq_some_iff.mp picked
        split at picked
        next eligible =>
          have equal := Option.some.inj picked
          subst decoded
          have positive : law {other | (past other).run = (past world).run} ≠ 0 := by
            rw [ObservationReplay.fiber_eq_assignment replay world]
            exact OraclePosterior.assignment_ne_zero _ _
          let := cond_isProbabilityMeasure (μ := law) positive
          simp only [event, chosen]
          rw [NativeGoldBatchFieldColumnLaw.conditional_uniform replay profile 0 v input parsed
            step world first bits eligible.2.1]
          calc
            _ ≤ ∫⁻ _current, (1 : ENNReal) / 2^258 ∂law[|{other | (past other).run = (past world).run}] := by
              apply lintegral_mono
              intro current
              exact BalancedTwoOpeningColumns.final_distinct_draws_coverage
                ((Fintype.card_fin _).trans domainSize) v.column.index.count.val eligible.2.2
            _ = _ := by simp
        next => contradiction

set_option maxHeartbeats 700000 in
/-- The small-distinct sample retained by an accepted batch witnesses the
event at the original first read, even if that read was a partial prequery. -/
theorem accepted_event {A Memory : Type} (program : OracleProgram.Program A) (world : World)
    (ctx : Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world (OracleProgram.run program world).run.2
      ctx choose fuel memory work)
    (responseFits : (NativeGoldBatchResponseBinding.payload ctx.opening).length < TranscriptFrame.lengthLimit)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (queries : ctx.parameters.queries.val = 128)
    (draw : Fin ctx.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize ctx.parameters.code))
    (typed : NativeGoldPcsDraws.typed (NativeGoldBlockCode.logSize ctx.parameters.code)
      ctx.parameters.queries.val work.sample.draws = some draw)
    (small : (Finset.univ.image draw).card < 8) :
    ∃ position, event (NativeGoldBlockCode.logSize ctx.parameters.code) ctx.parent.profile
      OracleProgramMachine.step (OracleProgram.runPrefix position program world).run world := by
  have seen := (NativeGoldBatchChallengeHistory.accepted_exposures ctx world work _
    choose fuel memory accepted).1
  obtain ⟨first⟩ := ProgramFirstStreamRead.recover program world _ seen
  obtain ⟨⟨frames, parent, valid, fits⟩, completion, _, executed, _, _⟩ := accepted
  have prepared := (NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed).prepared
  obtain ⟨context, _, parsed, _, _⟩ :=
    NativeGoldBatchPreparedChallenge.prepared_link ctx world work prepared frames parent valid fits responseFits
  let decoded := NativeGoldBatchPreparedChallenge.recovered ctx world work frames context
  have dimensions := (NativeGoldBlockCodeMeaning.constructor_log tables message block blowup ctx.parameters.code constructed).2
  have eligible : decoded.column.index.label = NativeGoldBatchColumns.label ∧
      decoded.column.index.domain.val = 2 ^ NativeGoldBlockCode.logSize ctx.parameters.code ∧
      decoded.column.index.count.val = 128 := ⟨rfl, dimensions, queries⟩
  have chosen : select (NativeGoldBlockCode.logSize ctx.parameters.code) OracleProgramMachine.step
      (OracleProgram.runPrefix first.position program world).run = some decoded := by
    unfold select
    have parsed' : NativeGoldBatchChallengeLink.parse (NativeGoldBatchColumnRequestLaw.input ctx work world) =
        some decoded := parsed
    simp only [first.selected, Option.bind_eq_bind, Option.bind_some, parsed', eligible, and_self, ite_true]
  have sampled := NativeGoldBatchParsedDraws.values_typed ctx world work prepared frames parent valid fits
    responseFits decoded parsed
  change NativeIndexFirstReadLaw.values (NativeGoldBlockCode.logSize ctx.parameters.code)
    (decoded.column.index.request ctx.parent.profile).transcript decoded.column.index.label decoded.column.index.domain
    decoded.column.index.count world =
      NativeGoldPcsDraws.typed (NativeGoldBlockCode.logSize ctx.parameters.code)
        ctx.parameters.queries.val work.sample.draws at sampled
  refine ⟨first.position, ?_⟩
  simp only [event, chosen, NativeGoldBatchFieldColumnLaw.event, sampled, typed]
  exact small

/-- The same bound can be charged over all original observation indices
of one adaptive native program. -/
theorem failure_le_expected_observations {A : Type} (bits : ℕ) (domainSize : 2^bits = 32)
    (profile : Digest) (program : OracleProgram.Program A) :
    law {world | ∃ position, event bits profile OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run world} ≤
      ∫⁻ world, ((OracleProgram.run program world).run.2.length : ENNReal) * (1 / 2^258) ∂law := by
  let cap : ENNReal := 1 / 2^258
  let score (packet : Packet (OracleProgram.Program A) A) :=
    (select bits OracleProgramMachine.step packet).elim 0 (fun _ => cap)
  have upper (packet : Packet (OracleProgram.Program A) A) : score packet ≤ cap := by
    cases chosen : select bits OracleProgramMachine.step packet <;> simp [score, chosen]
  have absent (packet : Packet (OracleProgram.Program A) A)
      (none : CausalSeedExposure.request OracleProgramMachine.step packet.1 = none) :
      score packet = 0 := by
    simp [score, select, CausalStreamExposure.firstRead, none]
  let atPosition (position : ℕ) := {world | event bits profile OracleProgramMachine.step
    (OracleProgram.runPrefix position program world).run world}
  have averaged (position : ℕ) :
      law (atPosition position) ≤ ∫⁻ world, score (OracleProgram.runPrefix position program world).run ∂law := by
    have replay := OracleProgram.prefix_replay position program
    have measurable : MeasurableSet (atPosition position) := by
      apply OracleProgramHistory.event_measurable replay (event bits profile OracleProgramMachine.step)
      intro packet
      cases selected : select bits OracleProgramMachine.step packet with
      | none => simp [event, selected]
      | some decoded =>
        simp only [event, selected]
        exact NativeGoldBatchFieldColumnLaw.event_measurable replay profile 0 decoded bits _
    rw [OracleHistoryComposition.average_event replay law _ measurable]
    apply lintegral_mono
    intro world
    cases selected : select bits OracleProgramMachine.step (OracleProgram.runPrefix position program world).run with
    | some decoded =>
      simpa only [score, selected, Option.elim_some] using
        conditional_bound bits domainSize profile OracleProgramMachine.step replay world
    | none =>
      change (law[|{other | (OracleProgram.runPrefix position program other).run =
        (OracleProgram.runPrefix position program world).run}])
        {other | event bits profile OracleProgramMachine.step
          (OracleProgram.runPrefix position program other).run other} ≤ _
      have fiber := NativeShakeProjection.conditional_event_congr replay world
        (fun other => event bits profile OracleProgramMachine.step
          (OracleProgram.runPrefix position program other).run other)
        (fun other => event bits profile OracleProgramMachine.step
          (OracleProgram.runPrefix position program world).run other)
        (fun other same => by rw [same])
      rw [fiber]
      simp only [event, selected, Set.ofPred_false, measure_empty, zero_le]
  have union : {world | ∃ position, event bits profile OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run world} = ⋃ position, atPosition position := by
    ext world
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, atPosition]
  rw [union]
  calc
    _ ≤ ∑' position, law (atPosition position) := measure_iUnion_le _
    _ ≤ ∑' position : ℕ, ∫⁻ world, score (OracleProgram.runPrefix position program world).run ∂law :=
      ENNReal.tsum_le_tsum averaged
    _ = ∫⁻ world, ∑' position : ℕ, score (OracleProgram.runPrefix position program world).run ∂law :=
      (lintegral_tsum (fun position =>
        (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable)).symm
    _ ≤ _ := lintegral_mono (fun world => ProgramObservationClock.score_sum program world score cap upper absent)

end SmallSample

end

end FormalProof4FHE.HasteBoots.NativeGoldBatchCandidateSeparation
