module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttLinks
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupResidual
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening
public import FormalProof4FHE.HasteBoots.PrivateCoinByteAnyProfile
@[expose] public section

/-! Batch openings of the NTT links of the final key switch against the
candidate tables of `ConstructedGoldPbsNttLinks`.

`Wrong` is `ConstructedGoldNativeOpening.PublicWrong` for the
final-coefficient parameter object: some claimed row of an accepted batch
opening is not the query fold of the public-history cube of its source. The
natural reading of that cube is the candidate table `table` (`natural_public`).

Claimed: without `Wrong`, every claimed row of the batch is the native packed
fold of the candidate table at its query (`claims`); an accepted framed batch
opening with `Wrong` in a history is an executable batch-soundness witness on
that history (`witness`); the event `BatchCase` (some batch opening of some
NTT link of an accepted calibrated run in the machine history is `Wrong`) is
one failure of the registered final-coefficient target for all links, sides
and transcript profiles, hence `2^128 * Pr[BatchCase] ≤ (9/4096) * expected
work` (`batchCase_bound`; the underlying rate is
`PrivateCoinByteAllRisk.rate ≤ 18/2^141` per unit of expected work and
includes the shared hash event).

Not claimed: any statement about the folded rows or the transform relation. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttOpenings
open ConstructedGoldPbsNttLinks (table Link)
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsAlgebraicWork (parameters)
open ConstructedGoldNativeOpening (context PublicWrong publicCube)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open NativeGoldKeySwitchProductCandidates (natural)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldBatchPcsProgram (Context Prepared Scheduler)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- Some claimed row of the batch opening is not the query fold of the
public-history cube of its source. -/
def Wrong (bundle : Bundle) (dummy : Digest) (runtime : Context) (world : World) (work : Prepared)
    (history : List Observation) : Prop :=
  ∃ prepared, PublicWrong bundle .finalCoefficients runtime dummy world work prepared history

theorem context_eq (bundle : Bundle) (runtime : Context) (same : runtime.parameters = parameters bundle) :
    context bundle .finalCoefficients runtime = runtime := by
  cases runtime
  cases same
  rfl

/-- The natural reading of the public-history cube is the candidate table. -/
theorem natural_public (bundle : Bundle) (runtime : Context) (dummy digest root : Digest) (history : List Observation) (width : ℕ) :
    natural (publicCube bundle .finalCoefficients runtime dummy digest root history) width =
      table bundle dummy history (digest,root) width := by
  rw [ConstructedGoldNativeOpening.publicCube_eq_analysis]
  unfold GoldHistorySourceTable.table GoldCommonSourceTable.table GoldCommonSourceTable.cube table
    ConstructedGoldPbsProductCandidates.reader NativeGoldRelationCandidates.reading
  refine (NativeGoldRelationCandidates.natural_reindex _ _ width).trans ?_
  have length : (parameters bundle).code.messageLength.val =
      2^((parameters bundle).numVariables.val-(parameters bundle).leftVariables.val) :=
    (ConstructedGoldNativeOpening.geometry bundle .finalCoefficients runtime).2
  rw [dite_eq_left length]
  rfl

/-- An interpreted native query folds a cube to the native packed fold of its natural reading. -/
theorem query_fold {n w : ℕ} (models : List Pair) (length : models.length = n)
    (query : ExtensionQuery.Broadcast Goldilocks w n)
    (read : NativeGoldCoefficientsQuery.interpret w n ⟨models,none⟩ = some query)
    (cube : MatrixFold.Cube n → Fin w → Goldilocks) :
    List.ofFn (query.query.fold cube) = List.ofFn (NativeGoldTailSource.fold w models (natural cube w) 0) := by
  subst length
  have same : query.query = NativeGoldPackedFoldQuery.query w models :=
    NativeGoldSingleSourceMeaning.query_ext _ _ ((QueryRectangularNativeMeaning.interpreted_list _ _ _ _ read).trans
      (NativeGoldPackedFoldQuery.query_list _ _).symm)
  rw [same]
  exact (NativeGoldKeySwitchProductCandidates.natural_fold rfl models models rfl cube).symm

/-- A correctly opened query returns the native fold of the selected public cube. -/
theorem claims_public (bundle : Bundle) (stage : Stage) (dummy : Digest) (runtime : Context) (world : World) (work : Prepared)
    (history : List Observation)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram (context bundle stage runtime)) world).run.1 = .prepared work)
    (right : ¬PublicWrong bundle stage runtime dummy world work prepared history)
    (j : ℕ) (query : NativeGoldPcsWire.Query) (value : NativeLookupRequestWire.Row)
    (queryAt : runtime.queries.val[j]? = some query) (valueAt : runtime.values.val[j]? = some value)
    (length : value.val.length = (ClassicalGoldRoleBundle.parameters bundle stage).width.val) :
    value.val.map goldValue = List.ofFn (NativeGoldTailSource.fold (ClassicalGoldRoleBundle.parameters bundle stage).width.val query.models
      (natural (publicCube bundle stage runtime dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (ClassicalGoldRoleBundle.parameters bundle stage))) runtime.root history)
        (ClassicalGoldRoleBundle.parameters bundle stage).width.val) 0) := by
  have binding := (NativeGoldBatchPcsProgram.prepared_binding (context bundle stage runtime) world work prepared).2.2
  have queries : work.binding.queries = runtime.queries := binding.1
  have values : work.binding.values = runtime.values := binding.2
  obtain ⟨inside,selected⟩ := List.getElem?_eq_some_iff.mp queryAt
  have bound : j < work.binding.queries.val.length := by rw [queries]; exact inside
  have agree := not_not.mp (fun different => right ⟨⟨j,bound⟩,different⟩)
  have got : work.binding.queries.val.get ⟨j,bound⟩ = query := by
    rw [List.get_eq_getElem]
    simp only [queries]
    exact selected
  have read := BatchOpeningNativeObligation.query_read (context bundle stage runtime) world work prepared ⟨j,bound⟩
  have arity := NativeGoldBatchFinishingMeaning.prepared_query_length (context bundle stage runtime) world work prepared ⟨j,bound⟩
  rw [got] at read arity
  have folded : List.ofFn ((BatchOpeningNativeObligation.query (context bundle stage runtime) world work prepared
        ⟨j,bound⟩).query.fold (publicCube bundle stage runtime dummy
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (ClassicalGoldRoleBundle.parameters bundle stage))) runtime.root history)) =
      List.ofFn (NativeGoldTailSource.fold (ClassicalGoldRoleBundle.parameters bundle stage).width.val query.models
        (natural (publicCube bundle stage runtime dummy
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (ClassicalGoldRoleBundle.parameters bundle stage))) runtime.root history)
          (ClassicalGoldRoleBundle.parameters bundle stage).width.val) 0) := query_fold query.models arity _ read _
  refine (Eq.trans ?_ (congrArg List.ofFn agree)).trans folded
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn,length]
  · intro lane first second
    rw [List.getElem_map,List.getElem_ofFn]
    simp only [NativeGoldBatchFixedResponseData.claimed,values,valueAt,Option.map_some,Option.getD_some]
    rw [List.getElem?_eq_getElem (by rw [List.length_map] at first; exact first),Option.getD_some]

/-- Without `Wrong`, every claimed row of full width is the native packed
fold of the candidate table of the source at its query. -/
theorem claims (bundle : Bundle) (dummy : Digest) (runtime : Context) (world : World) (work : Prepared)
    (history : List Observation)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram (context bundle .finalCoefficients runtime)) world).run.1 = .prepared work)
    (right : ¬Wrong bundle dummy runtime world work history)
    (j : ℕ) (query : NativeGoldPcsWire.Query) (value : NativeLookupRequestWire.Row)
    (queryAt : runtime.queries.val[j]? = some query) (valueAt : runtime.values.val[j]? = some value)
    (length : value.val.length = (parameters bundle).width.val) :
    value.val.map goldValue = List.ofFn (NativeGoldTailSource.fold (parameters bundle).width.val query.models
      (table bundle dummy history
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle)),runtime.root) (parameters bundle).width.val) 0) := by
  simpa only [natural_public] using claims_public bundle .finalCoefficients dummy runtime world work history
    prepared (fun wrong => right ⟨prepared,wrong⟩) j query value queryAt valueAt length

/-- An accepted framed batch opening with a wrong claim in `history` is an
executable batch-soundness witness on `history`, for any goal context with the
same parameters and profile. -/
theorem witness {Memory : Type} (bundle : Bundle) (dummy : Digest) (runtime : Context) (world : World) (work : Prepared)
    (history : List Observation) (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (responseFits : (NativeGoldBatchResponseBinding.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world history (context bundle .finalCoefficients runtime) choose fuel memory work)
    (wrong : Wrong bundle dummy runtime world work history)
    (goal : Context) (same : (context bundle .finalCoefficients runtime).parameters = goal.parameters)
    (profile : runtime.parent.profile = goal.parent.profile) :
    Nonempty (ClosedByteMachineExecutableSoundness.Witness Memory dummy goal
      (ConstructedGoldArithmeticCalibration.radius .finalCoefficients) world history) := by
  obtain ⟨prepared,different⟩ := wrong
  obtain ⟨before,parent,valid,fits⟩ := id accepted.1
  obtain ⟨digest,_,parsed,_,_⟩ := NativeGoldBatchPreparedChallenge.prepared_link (context bundle .finalCoefficients runtime) world work
    prepared before parent valid fits responseFits
  have falseClaim := ConstructedGoldNativeOpening.public_wrong_implies_falseClaim bundle .finalCoefficients runtime dummy world work
    prepared accepted.1 responseFits _ parsed history different
  let anchor := ConstructedGoldNativeOpening.target bundle .finalCoefficients runtime
  have unique : 2*ConstructedGoldArithmeticCalibration.radius .finalCoefficients <
      2^(NativeGoldBlockCode.logSize (context bundle .finalCoefficients runtime).parameters.code) -
        (context bundle .finalCoefficients runtime).parameters.code.messageBlocks.val+1 := by
    have height : NativeGoldBlockCode.logSize (context bundle .finalCoefficients runtime).parameters.code =
        NativeBrakedownCalibration.height .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients) :=
      anchor.compatible.height
    have message : (context bundle .finalCoefficients runtime).parameters.code.messageBlocks.val =
        NativeBrakedownCalibration.message .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients) :=
      anchor.compatible.message
    rw [height,message]
    decide +kernel
  let analysis : NativeGoldBatchLifetimeSoundness.Witness Memory dummy goal
      (ConstructedGoldArithmeticCalibration.radius .finalCoefficients) world history :=
    { candidate := context bundle .finalCoefficients runtime
      sameParameters := same
      sameProfile := profile
      primitive := (ConstructedGoldNativeOpening.origin bundle .finalCoefficients runtime).primitiveAt _ rfl
      capacity := (ConstructedGoldNativeOpening.origin bundle .finalCoefficients runtime).capacityAt _ rfl
      choose := choose
      verifierFuel := fuel
      memory := memory
      work := work
      decoded := _
      parsed := parsed
      responseFits := responseFits
      accepted := accepted
      falseClaim := falseClaim }
  exact ⟨ClosedByteMachineExecutableSoundness.ofAnalysis analysis anchor.tables anchor.message anchor.block anchor.blowup
    anchor.constructed unique⟩

/-- At some horizon the machine history contains an accepted calibrated run
with a wrong claim in some batch opening of some NTT link of the final key switch. -/
def BatchCase (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
      (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))))
      (slot : ℕ)
      (link : Link (original witness.ctx) execution.2 prior reached
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 slot),
      ∃ receipt ∈ link.child.completion.receipts,
        Wrong bundle dummy
          (receipt.call.context (nativeContext (original witness.ctx) prior).front.tables
            (nativeContext (original witness.ctx) prior).front.fieldFuel receipt.before)
          execution.2 receipt.work (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2

/-- The batch case is a failure of the registered final-coefficient target. -/
theorem batchCase_failure (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : BatchCase Memory bundle code publicData privateData dummy execution) :
    PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
      (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,slot,link,receipt,member,wrong⟩ := failed
  subst calibrated
  obtain ⟨same,responseFits,accepted⟩ := ConstructedGoldPbsNttLinks.member_accepted (ctx := original ctx) memory work progress computed
    link receipt member
  have equal := context_eq ctx.bundle (receipt.call.context (nativeContext (original ctx) prior).front.tables
    (nativeContext (original ctx) prior).front.fieldFuel receipt.before) same
  rw [← equal] at accepted
  obtain ⟨native⟩ := witness ctx.bundle dummy _ execution.2 receipt.work _ _ _ receipt.memory responseFits accepted wrong
    (PrivateCoinByteAnyProfile.withProfile (ClassicalGoldRoleBundle.target ctx.bundle (roleIndex .finalCoefficients))
      receipt.before.profile).ctx rfl rfl
  refine ⟨receipt.before.profile,fuel,?_⟩
  rw [PrivateCoinByteLineage.history_run]
  exact ⟨native⟩

/-- One charge for all batch openings of all NTT links, at the `2^128` scale. -/
theorem batchCase_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution} ≤
      (9/4096 : ENNReal) * PrivateCoinByteWork.expectedWork coins code publicData privateData :=
  (mul_le_mul' le_rfl (measure_mono (fun execution failed =>
    batchCase_failure Memory bundle code publicData privateData dummy execution failed))).trans
    (PrivateCoinByteAnyProfile.scaled_lifetime_bound coins Memory code publicData privateData dummy
      (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttOpenings
