module
public import FormalProof4FHE.HasteBoots.NativeFinalEarlyReceipt
public import FormalProof4FHE.HasteBoots.NativeGoldSingleCandidateSeparation
public import FormalProof4FHE.HasteBoots.SingleOpeningFieldProximityCoverage
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFinalMatrixSeparation
open NativeGoldPcsExecution (Context)
open NativeRootMessage (Digest)
open NativeFields (Goldilocks goldilocksModulus)
open NativeTranscript (Observation)
open NativeIndexExposureRisk (Packet)
open SingleOpeningFieldInputView (View)
open NativeGoldSingleCandidateSeparation (knownAt matrixBad)
open SingleOpeningFirstFieldSource (selectedLog)
open InputIndexedOracle (World Input law)
open OracleProgram (Program run runPrefix)
open OracleComp OracleSpec MeasureTheory ProbabilityTheory
noncomputable section

def bad (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (history : List Observation) (field : View) (vector : Fin field.count.val → Goldilocks) : Prop :=
  if same : field.count.val = SingleOpeningFieldMatrix.count ctx then
    let log := selectedLog dummy history field
    matrixBad ctx primitive (knownAt dummy field.data.context field.data.root ctx.parameters.code log)
      (SingleOpeningSelectedWord.word dummy field.data.context field.data.root ctx log)
      (SingleOpeningFieldMatrix.reshape ctx field.count.val same vector)
  else False

theorem uniform_bound (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (history : List Observation) (field : View)
    (domain : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8) (width : ctx.parameters.width.val = 4) :
    Pr{let vector ← $ᵗ (Fin field.count.val → Goldilocks)}[bad dummy ctx primitive history field vector] ≤
      (1 : ENNReal)/2^227 := by
  by_cases same : field.count.val = SingleOpeningFieldMatrix.count ctx
  · let log := selectedLog dummy history field
    let test := matrixBad ctx primitive (knownAt dummy field.data.context field.data.root ctx.parameters.code log)
      (SingleOpeningSelectedWord.word dummy field.data.context field.data.root ctx log)
    have sameEvent := prEvent_congr ($ᵗ (Fin field.count.val → Goldilocks))
      (bad dummy ctx primitive history field)
      (fun vector => test (SingleOpeningFieldMatrix.reshape ctx field.count.val same vector))
      (fun vector => by simp only [bad, same, dite_true]; rfl)
    rw [sameEvent, SingleOpeningFieldMatrix.uniform_reshape ctx field.count.val same]
    exact NativeGoldSingleCandidateSeparation.uniform_bound ctx primitive _ _ domain messages width
  · have zero := (SampleableType.prEvent_uniformSample_eq_zero_iff
        (bad dummy ctx primitive history field)).mpr (fun _ => by simp [bad, same])
    rw [zero]
    exact zero_le

def Failure {A : Type} (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (program : Program A) (world : World) : Prop :=
  ∃ position, SingleOpeningFieldExposure.event ctx.transcript.profile OracleProgramMachine.step
    (fun packet field => bad dummy ctx primitive packet.2 field) (runPrefix position program world).run world

theorem lifetime {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (domain : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8) (width : ctx.parameters.width.val = 4) :
    law {world | Failure dummy ctx primitive program world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law := by
  let test := fun (packet : Packet (Program A) A) field => bad dummy ctx primitive packet.2 field
  let risk := SingleOpeningFieldExposure.risk OracleProgramMachine.step test
  let event := SingleOpeningFieldExposure.event ctx.transcript.profile OracleProgramMachine.step test
  have cap (packet : Packet (Program A) A) : risk packet ≤ (1 : ENNReal)/2^227 := by
    cases chosen : SingleOpeningFieldExposure.select OracleProgramMachine.step packet with
    | none => simp [risk, SingleOpeningFieldExposure.risk, chosen]
    | some field =>
      simpa only [risk, SingleOpeningFieldExposure.risk, chosen, test] using
        (uniform_bound dummy ctx primitive packet.2 field domain messages width)
  have absent (packet : Packet (Program A) A)
      (none : CausalSeedExposure.request OracleProgramMachine.step packet.1 = none) : risk packet = 0 := by
    simp [risk, SingleOpeningFieldExposure.risk, SingleOpeningFieldExposure.select, CausalStreamExposure.firstRead, none]
  have union : {world | Failure dummy ctx primitive program world} =
      ⋃ position, {world | event (runPrefix position program world).run world} := by
    ext world
    simp only [Failure, Set.mem_ofPred_eq, Set.mem_iUnion, event, test]
  rw [union]
  calc
    _ ≤ ∑' position, law {world | event (runPrefix position program world).run world} := measure_iUnion_le _
    _ ≤ ∑' position : ℕ, ∫⁻ world, risk (runPrefix position program world).run ∂law :=
      ENNReal.tsum_le_tsum (fun position => SingleOpeningFieldExposure.averaged_event_le ctx.transcript.profile
        OracleProgramMachine.step test (OracleProgram.prefix_replay position program))
    _ = ∫⁻ world, ∑' position : ℕ, risk (runPrefix position program world).run ∂law :=
      (lintegral_tsum (fun position =>
        (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) risk).aemeasurable)).symm
    _ ≤ _ := lintegral_mono (fun world => ProgramObservationClock.score_sum program world risk _ cap absent)

theorem failure_congr {A : Type} (program : Program A) (world : World) (dummy : Digest)
    (left right : Context) (parameters : left.parameters = right.parameters)
    (leftPrimitive : GoldCommonSourceTable.Primitive left.parameters)
    (rightPrimitive : GoldCommonSourceTable.Primitive right.parameters) :
    Failure dummy left leftPrimitive program world ↔ Failure dummy right rightPrimitive program world := by
  have tests (history : List Observation) (field : View) :
      bad dummy left leftPrimitive history field = bad dummy right rightPrimitive history field := by
    cases left
    cases right
    simp only at parameters
    cases parameters
    rfl
  unfold Failure
  apply exists_congr
  intro position
  cases chosen : SingleOpeningFieldExposure.select OracleProgramMachine.step (runPrefix position program world).run with
  | none => simp only [SingleOpeningFieldExposure.event, chosen]
  | some field =>
    simp only [SingleOpeningFieldExposure.event, chosen]
    apply exists_congr
    intro fuel
    rw [NativeFinalEarlyReceipt.field_values_profile field left.transcript.profile right.transcript.profile fuel world, tests]

open NativeFinalPairedAvailability (AtCut AcceptedReceipt)

theorem accepted_failure {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world evidence.work (run program world).run.2 evidence.origin)
    (failure : matrixBad ctx evidence.origin.primitive (knownAt dummy view.context ctx.root ctx.parameters.code view.log)
      (SingleOpeningRectangularChecks.source ctx world evidence.work view.prepared
        (SingleOpeningRectangularChecks.Frozen dummy view.context evidence.work view.log))
      (SingleOpeningRectangularData.Weights ctx world evidence.work view.prepared evidence.work.random)) :
    Failure dummy ctx evidence.origin.primitive program world := by
  let field := cut.decoded.field
  let input := SingleOpeningFirstFieldSource.input field
  have retained := SingleOpeningFirstFieldSource.recover_append dummy (runPrefix cut.read.position program world).run.2
    ((run program world).run.2.drop cut.read.position) field cut.source cut.frozen
  rw [cut.read.history, List.take_append_drop] at retained
  obtain ⟨before, offset, values, after, _, positive, split, _⟩ :=
    SingleOpeningFirstFieldSource.recover_sound dummy _ field cut.source retained
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world input offset values positive
    (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
  let old := (runPrefix first.position program world).run.2
  let bytes := InputIndexedOracle.bytes world input first.offset first.count
  let tail := (run program world).run.2.drop (first.position + 1)
  have nonempty : bytes ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [InputIndexedOracle.bytes_length]
    exact first.positive
  obtain ⟨bound, atPosition⟩ := List.getElem?_eq_some_iff.mp first.outputAt
  have parts := List.take_append_drop first.position (run program world).run.2
  rw [List.drop_eq_getElem_cons bound, atPosition, ← first.history] at parts
  change old ++ .output input first.offset bytes :: tail = (run program world).run.2 at parts
  have atFirst := SingleOpeningFirstFieldSource.recover_at dummy old tail field first.offset bytes first.fresh nonempty
  rw [parts] at atFirst
  have log := Option.some.inj (retained.symm.trans atFirst)
  have parsedField := SingleOpeningFirstFieldSource.linked_field_parsed key cut.decoded cut.parsed
  have owner := SourceHistoryOwnerLog.single_recovered dummy (run program world).run.2 field parsedField cut.source retained
  have workRoot := (NativeGoldPcsOpeningChecks.prepared_parameters ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query
    ctx.claimed ctx.opening ctx.fieldFuel world evidence.work view.prepared).2.2
  have viewOwner := SourceHistoryOwnerLog.of_snapshot dummy (run program world).run.2 view.context evidence.work.root 0
    view.log (view.snapshots 0)
  have context : view.context = field.data.context := Option.some.inj (view.hashed.symm.trans cut.contextAt)
  rw [context, workRoot, ← cut.rootAt] at viewOwner
  have sameLog := viewOwner.symm.trans (owner.trans log)
  have parsed := (congrArg SingleOpeningChallengeLink.parse evidence.keyEq).trans cut.parsed
  obtain ⟨⟨frames, parent, valid, fits⟩, _, _, _, _, _⟩ := evidence.accepted
  have origin := SingleOpeningPreparedChallenge.parsed_origin evidence.receipt view.prepared frames parent valid fits
    evidence.responseFits cut.decoded parsed
  have count : field.count.val = SingleOpeningFieldMatrix.count ctx := by
    change cut.decoded.field.count.val = _
    rw [origin.1]
    exact SingleOpeningFieldMatrix.prepared_count ctx world evidence.work view.prepared
  have complete := SingleOpeningFieldProximityCoverage.complete evidence.receipt
  let vector : Fin field.count.val → Goldilocks := fun index => (evidence.receipt.state.values[index.val]?.getD 0 : ℕ)
  have sampled : NativeFieldVectorLaw.values goldilocksModulus ctx.fieldFuel field.count.val
      (field.phase ctx.transcript.profile) world = some vector := by
    change NativeFieldVectorValues.project goldilocksModulus field.count.val 0
      (SingleOpeningPreparedChallenge.collected ctx.transcript.profile ctx.fieldFuel cut.decoded world).1 = some vector
    rw [origin.2.2.1]
    simp only [NativeFieldVectorValues.project, complete, ite_true, Nat.zero_add]
    rfl
  have reshaped : SingleOpeningFieldMatrix.reshape ctx field.count.val count vector =
      SingleOpeningRecoveredMatrix.random ctx evidence.receipt.state := by
    have projected := SingleOpeningFieldMatrix.project_random ctx field.count.val count evidence.receipt.state complete
    simp only [NativeFieldVectorValues.project, complete, ite_true, Nat.zero_add, Option.map_some] at projected
    exact Option.some.inj projected
  have converted := failure
  rw [SingleOpeningSelectedWord.prepared_word dummy view.context ctx world evidence.work view.prepared evidence.origin view.log,
    SingleOpeningRecoveredMatrix.prepared_random evidence.receipt view.prepared, context, sameLog, ← cut.rootAt] at converted
  have badSample : bad dummy ctx evidence.origin.primitive old field vector := by
    simp only [bad, count, dite_true, reshaped]
    exact converted
  refine ⟨first.position, ?_⟩
  have selected : SingleOpeningFieldExposure.select OracleProgramMachine.step (runPrefix first.position program world).run =
      some field := by
    unfold SingleOpeningFieldExposure.select
    rw [first.selected]
    exact parsedField
  rw [SingleOpeningFieldExposure.event, selected]
  exact ⟨ctx.fieldFuel, by rw [sampled]; exact badSample⟩

/-- Extract the exact accepted native view and either retain separation
or charge its failure at the first field read. -/
theorem separated_view_or_failure {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key) :
    Failure dummy ctx evidence.origin.primitive program world ∨
    NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
    ∃ view : SingleOpeningRectangularAcceptance.View dummy ctx world evidence.work (run program world).run.2 evidence.origin,
      ¬ matrixBad ctx evidence.origin.primitive (knownAt dummy view.context ctx.root ctx.parameters.code view.log)
        (SingleOpeningRectangularChecks.source ctx world evidence.work view.prepared
          (SingleOpeningRectangularChecks.Frozen dummy view.context evidence.work view.log))
        (SingleOpeningRectangularData.Weights ctx world evidence.work view.prepared evidence.work.random) := by
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy ctx world evidence.work evidence.origin
    (run program world).run.2 evidence.choose evidence.fuel evidence.memory evidence.accepted
    ((OracleProgram.run_replay program).truthful world) with views | bad
  · obtain ⟨view⟩ := views
    by_cases separated : matrixBad ctx evidence.origin.primitive (knownAt dummy view.context ctx.root ctx.parameters.code view.log)
        (SingleOpeningRectangularChecks.source ctx world evidence.work view.prepared
          (SingleOpeningRectangularChecks.Frozen dummy view.context evidence.work view.log))
        (SingleOpeningRectangularData.Weights ctx world evidence.work view.prepared evidence.work.random)
    · exact Or.inl (accepted_failure cut evidence view separated)
    · exact Or.inr (Or.inr ⟨view, separated⟩)
  · exact Or.inr (Or.inl bad)

end
end FormalProof4FHE.HasteBoots.NativeFinalMatrixSeparation
