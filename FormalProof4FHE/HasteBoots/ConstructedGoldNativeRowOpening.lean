module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource
@[expose] public section

/-! An actual accepted single source opening returns its original raw row's
field interpretation of the original native query fold, or pays the existing
single-opening events. No helper scalar packing or replacement query is used. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private def reference (bundle : Bundle) (stage : Stage) (runtime : Context) : NativeGoldBatchPcsProgram.Context :=
  ⟨runtime.tables,parameters bundle stage,runtime.transcript,runtime.root,⟨[],by decide⟩,⟨[],by decide⟩,
    ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩,runtime.fieldFuel⟩

theorem claimed_width (runtime : Context) (world : World) (work : Prepared)
    (prepared : (run runtime.prefix world).run.1 = .prepared work) : runtime.claimed.val.length = runtime.parameters.width.val := by
  obtain ⟨geometry,state,weights,sample,planRoot,test,evaluation,jobs,encoded,_,rfl⟩ :=
    NativeGoldPcsWorkers.prepared_origin runtime.tables runtime.parameters runtime.transcript runtime.root runtime.query runtime.claimed
      runtime.opening runtime.fieldFuel world work prepared
  have original := NativeGoldPcsEncoding.encoded_origin runtime.tables runtime.parameters runtime.transcript runtime.root runtime.query runtime.claimed
    runtime.opening runtime.fieldFuel world geometry state weights sample planRoot test evaluation encoded
  obtain ⟨next,prior,_,_,_⟩ := NativeGoldPcsColumns.columns_origin NativeGoldBlockCode.description runtime.parameters runtime.transcript runtime.root
    runtime.query runtime.claimed runtime.opening runtime.fieldFuel world geometry state weights sample original.1
  obtain ⟨_,_,bound,boundRead,_⟩ := NativeGoldPcsPrelude.sampling_origin NativeGoldBlockCode.description runtime.parameters runtime.transcript runtime.root
    runtime.query runtime.claimed runtime.opening runtime.fieldFuel world geometry (.finished state next) prior
  exact ((NativeGoldPcsBinding.check_iff _ _ _).mp (NativeGoldPcsBinding.bound_check NativeGoldBlockCode.description.row runtime.parameters
    runtime.transcript runtime.root runtime.query runtime.claimed world bound boundRead)).2.1

def query (bundle : Bundle) (stage : Stage) (runtime : Context) (same : runtime.parameters = parameters bundle stage)
    (world : World) (work : Prepared) (prepared : (run runtime.prefix world).run.1 = .prepared work) :=
  RegistryPublicSourceObligation.query same (SingleOpeningNativeObligation.query runtime world work prepared)

def source (bundle : Bundle) (stage : Stage) (runtime : Context) (dummy : Digest) (world : World) (history : List Observation) :=
  ConstructedGoldNativeSource.logical bundle stage dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history (parameters bundle stage).numVariables.val

def expected (bundle : Bundle) (stage : Stage) (runtime : Context) :=
  RegistryPublicSourceObligation.rowValue (parameters bundle stage) runtime.claimed

def Correct (bundle : Bundle) (stage : Stage) (runtime : Context) (same : runtime.parameters = parameters bundle stage)
    (dummy : Digest) (world : World) (work : Prepared) (prepared : (run runtime.prefix world).run.1 = .prepared work)
    (history : List Observation) : Prop :=
  expected bundle stage runtime = (query bundle stage runtime same world work prepared).query.fold (source bundle stage runtime dummy world history)

theorem query_read (bundle : Bundle) (stage : Stage) (runtime : Context) (same : runtime.parameters = parameters bundle stage)
    (world : World) (work : Prepared) (prepared : (run runtime.prefix world).run.1 = .prepared work) :
    NativeGoldCoefficientsQuery.interpret (parameters bundle stage).width.val (parameters bundle stage).numVariables.val
      ⟨runtime.query.models,none⟩ = some (query bundle stage runtime same world work prepared) :=
  RegistryPublicSourceObligation.read_transport same _ _ (SingleOpeningNativeObligation.query_read runtime world work prepared)

theorem wrong_falseClaim (bundle : Bundle) (stage : Stage) (runtime : Context) (same : runtime.parameters = parameters bundle stage)
    (dummy : Digest) (world : World) (work : Prepared) (prepared : (run runtime.prefix world).run.1 = .prepared work)
    (history : List Observation) {sample : NativeIndexRequest.Result}
    (sampler : SingleOpeningSamplingReceipt.Receipt runtime world work sample) (framed : SingleOpeningAvailability.Framed runtime)
    (responseFits : (SingleOpeningColumnLaw.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (decoded : SingleOpeningChallengeLink.View) (parsed : SingleOpeningChallengeLink.parse (SingleOpeningColumnLaw.input sampler world) = some decoded)
    (wrong : ¬Correct bundle stage runtime same dummy world work prepared history) :
    SingleOpeningCausalCoverage.FalseClaim dummy runtime (ConstructedGoldNativeHelperOpening.actualOrigin bundle stage runtime same)
      decoded history (ConstructedGoldArithmeticCalibration.radius stage) := by
  let ref := reference bundle stage runtime
  let origin := ConstructedGoldNativeHelperOpening.actualOrigin bundle stage runtime same
  let refOrigin := ConstructedGoldNativeOpening.origin bundle stage ref
  have compatible := HelperPublicSource.compatible runtime ref origin refOrigin same rfl world work prepared dummy history
  have cubeEq : GoldHistoryPublicExtraction.cube ref dummy
      (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history
      (ConstructedGoldArithmeticCalibration.radius stage) (refOrigin.capacityAt ref rfl) (HelperPublicSource.geometry runtime ref same world work prepared) =
      source bundle stage runtime dummy world history := ConstructedGoldNativeSource.publicCube_eq_logical bundle stage ref dummy _ runtime.root history
  have encoded := BatchClaimShape.row_encoding runtime.parameters.width.val runtime.claimed (claimed_width runtime world work prepared)
  apply (SingleOpeningNativeObligation.false_claim_iff sampler prepared framed responseFits dummy origin decoded parsed history
    (ConstructedGoldArithmeticCalibration.radius stage) (RegistryPublicSourceObligation.rowValue runtime.parameters runtime.claimed) encoded).mpr
  intro sourceLog recovered
  apply RegistryPublicSourceObligation.fold_mismatch same _ _ _ _ _ _ (RegistryPublicSourceObligation.query_heq same _)
    (compatible _ (ConstructedGoldNativeOpening.radius_small bundle stage ref) framed responseFits sample sampler decoded parsed sourceLog recovered)
    (RegistryPublicSourceObligation.rowValue_heq same runtime.claimed)
  intro correct
  apply wrong
  exact correct.trans (congrArg (fun table => (query bundle stage runtime same world work prepared).query.fold table) cubeEq)

theorem truth_or_covered {A Memory : Type} (bundle : Bundle) (stage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original stage) (runtime : Context) (same : runtime.parameters = parameters bundle stage)
    (program : OracleProgram.Program A) (dummy : Digest) (world : World) (work : Prepared)
    (prepared : (run runtime.prefix world).run.1 = .prepared work) {sample : NativeIndexRequest.Result}
    (sampler : SingleOpeningSamplingReceipt.Receipt runtime world work sample) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (verifierFuel : ℕ) (memory : Memory) (decoded : SingleOpeningChallengeLink.View)
    (parsed : SingleOpeningChallengeLink.parse (SingleOpeningColumnLaw.input sampler world) = some decoded)
    (responseFits : (SingleOpeningColumnLaw.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 runtime choose verifierFuel memory work) :
    Correct bundle stage runtime same dummy world work prepared (run program world).run.2 ∨
    AcceptedSingleProgramCoverage.Covered program world dummy runtime (ConstructedGoldNativeHelperOpening.actualOrigin bundle stage runtime same)
      (ConstructedGoldArithmeticCalibration.radius stage) := by
  classical
  by_cases correct : Correct bundle stage runtime same dummy world work prepared (run program world).run.2
  · exact Or.inl correct
  · right
    apply AcceptedSingleProgramCoverage.accepted_coverage program world dummy sampler
      (ConstructedGoldNativeHelperOpening.actualOrigin bundle stage runtime same) choose verifierFuel memory decoded parsed responseFits accepted
      (ConstructedGoldArithmeticCalibration.radius stage)
      (by rw [same,ConstructedGoldRoleSourceDescriptors.source_width bundle stage original]; decide)
    exact wrong_falseClaim bundle stage runtime same dummy world work prepared (run program world).run.2 sampler accepted.1 responseFits decoded parsed correct

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening
