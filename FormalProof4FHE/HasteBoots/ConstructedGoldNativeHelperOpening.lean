module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
public import FormalProof4FHE.HasteBoots.HelperPublicSourceObligation
public import FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage
public import FormalProof4FHE.HasteBoots.AllocatedSingleOpeningOrigin
public import FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut
@[expose] public section

/-! Actual native single-opening helper terminals evaluate the original
three-lane rectangular decoder, or enter the actual program's existing PCS
failure events. Runtime contexts are retained; the empty batch adapter is
used only to identify the already defined public analysis decoder. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex entry)
open NativeGoldPcsExecution (Context)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeFields (Goldilocks)
open NativeExtensionFields (Goldilocks3 goldilocksBasis)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private def reference (bundle : Bundle) (stage : Stage) (runtime : Context) : NativeGoldBatchPcsProgram.Context :=
  ⟨runtime.tables,parameters bundle stage,runtime.transcript,runtime.root,⟨[],by decide⟩,⟨[],by decide⟩,
    ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩,runtime.fieldFuel⟩

def actualOrigin (bundle : Bundle) (stage : Stage) (runtime : Context)
    (same : runtime.parameters = parameters bundle stage) : CacheBackedSingleOpening.Origin runtime :=
  AllocatedSingleOpeningOrigin.ofEntry (entry bundle (roleIndex stage))
    (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage)) runtime same

theorem actualOrigin_data (bundle : Bundle) (stage : Stage) (runtime : Context)
    (same : runtime.parameters = parameters bundle stage) :
    (actualOrigin bundle stage runtime same).request = (entry bundle (roleIndex stage)).request ∧
      (actualOrigin bundle stage runtime same).config = (entry bundle (roleIndex stage)).config := ⟨rfl,rfl⟩

def packed (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (dummy contextDigest root : Digest) (history : List Observation) :
    MatrixFold.Cube (parameters bundle stage).numVariables.val → Fin 3 → Goldilocks :=
  fun cell lane => ConstructedGoldNativeSource.logical bundle stage dummy contextDigest root history
    (parameters bundle stage).numVariables.val cell
    (Fin.cast (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1.symm lane)

def scalar (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (dummy contextDigest root : Digest) (history : List Observation) :
    MatrixFold.Cube (parameters bundle stage).numVariables.val → Goldilocks3 :=
  fun cell => PaddedExtension.decode (padding := 0) goldilocksBasis (packed bundle stage helper dummy contextDigest root history cell)

theorem scalar_at_cut {A : Type} {program : OracleProgram.Program A} {world : World} {input : InputIndexedOracle.Input}
    (first : ProgramFirstStreamRead.First program world input) (bundle : Bundle) (stage : Stage)
    (helper : roleIndex stage = 1 ∨ roleIndex stage = 3) (key : NativeCanonicalLookupWire.Source)
    (selected : NativeLookupCommonFirstCut.AtCut first key (parameters bundle stage)) (dummy : Digest) :
    scalar bundle stage helper dummy key.1 key.2 (run program world).run.2 =
      scalar bundle stage helper dummy key.1 key.2 (OracleProgram.runPrefix first.position program world).run.2 := by
  unfold scalar packed ConstructedGoldNativeSource.logical
  rw [selected.2.1]

/-- Literal native construction and raw-claim getters; no query interpretation
or decoder-value equality certificate is a field. -/
structure Terminal (bundle : Bundle) (stage : Stage) (runtime : Context) where
  point : Fin (parameters bundle stage).numVariables.val → NativeGoldExtensionArithmetic.Word
  converted : NativeGoldPcsWire.fromPairs (NativeGoldCoefficientsQuery.built (parameters bundle stage).width.val (List.ofFn point)).pairs = some runtime.query
  value : NativeGoldExtensionArithmetic.Word
  claimed : runtime.claimed = NativeSharedLookupHelpers.vector runtime.parameters.width value

def Terminal.pointValue {bundle : Bundle} {stage : Stage} {runtime : Context} (terminal : Terminal bundle stage runtime) :=
  fun index => NativeFieldWire.goldExtensionValue (terminal.point index)

private def rewidth {first second n : ℕ} (same : first = second)
    (query : ExtensionQuery.Broadcast Goldilocks first n) : ExtensionQuery.Broadcast Goldilocks second n := same ▸ query

private theorem read_rewidth {first second n : ℕ} (same : first = second)
    (raw : NativeGoldCoefficientsQuery.Query) (query : ExtensionQuery.Broadcast Goldilocks first n)
    (read : NativeGoldCoefficientsQuery.interpret first n raw = some query) :
    NativeGoldCoefficientsQuery.interpret second n raw = some (rewidth same query) := by
  subst second
  exact read

private theorem fold_rewidth {first second n : ℕ} (same : first = second)
    (query : ExtensionQuery.Broadcast Goldilocks first n) (table : MatrixFold.Cube n → Fin first → Goldilocks) :
    (fun lane => query.query.fold table (Fin.cast same.symm lane)) =
      (rewidth same query).query.fold (fun cell lane => table cell (Fin.cast same.symm lane)) := by
  subst second
  rfl

private theorem row_nonzero (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3) :
    (parameters bundle stage).numVariables.val ≠ 0 := by
  have actual := (ClassicalGoldRoleBundle.stage_geometry bundle stage).1
  rcases helper with main | final
  · rw [main] at actual
    change (parameters bundle stage).numVariables.val = 21 at actual
    omega
  · rw [final] at actual
    change (parameters bundle stage).numVariables.val = 11 at actual
    omega

private theorem query_eq (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (runtime : Context) (same : runtime.parameters = parameters bundle stage) (world : World) (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (run runtime.prefix world).run.1 = .prepared work) (terminal : Terminal bundle stage runtime) :
    rewidth (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1
      (RegistryPublicSourceObligation.query same (SingleOpeningNativeObligation.query runtime world work prepared)) =
      ExtensionQuery.coefficientsQuery (padding := 0) goldilocksBasis terminal.pointValue := by
  have models := NativeGoldPcsWire.fromPairs_spec _ _ terminal.converted
  have nativeRead := RegistryPublicSourceObligation.read_transport same _ _ (SingleOpeningNativeObligation.query_read runtime world work prepared)
  have moved := read_rewidth (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1 _ _ nativeRead
  have payload : (⟨runtime.query.models,none⟩ : NativeGoldCoefficientsQuery.Query) =
      ⟨(NativeGoldCoefficientsQuery.built 3 (List.ofFn terminal.point)).pairs,none⟩ := by
    rw [models,(ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1]
  rw [payload] at moved
  have original : NativeGoldCoefficientsQuery.interpret 3 (parameters bundle stage).numVariables.val
      ⟨(NativeGoldCoefficientsQuery.built 3 (List.ofFn terminal.point)).pairs,none⟩ =
      some (ExtensionQuery.coefficientsQuery (padding := 0) goldilocksBasis terminal.pointValue) := by
    rw [NativeGoldCoefficientsQuery.interpret,NativeGoldCoefficientsQuery.readPairs_built (padding := 0) terminal.point (by decide +kernel),Option.bind_some]
    simp only [NativeGoldCoefficientsQuery.readPost,Option.map_some,ExtensionQuery.coefficientsQuery,ite_eq_right (row_nonzero bundle stage helper)]
    rfl
  exact Option.some.inj (moved.symm.trans original)

private theorem coefficients_cast {width : ℕ} (same : width = 3) (value : Goldilocks3) :
    (fun lane : Fin 3 => NativeHelperPacking.coefficients goldilocksBasis width value (Fin.cast same.symm lane)) =
      PaddedExtension.encode (padding := 0) goldilocksBasis value := by
  subst width
  exact NativeHelperPacking.coefficients_padded goldilocksBasis 0 value

private theorem terminal_mismatch (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (runtime : Context) (same : runtime.parameters = parameters bundle stage) (dummy : Digest) (world : World)
    (work : NativeGoldPcsWorkers.Prepared) (prepared : (run runtime.prefix world).run.1 = .prepared work)
    (terminal : Terminal bundle stage runtime) (history : List Observation)
    (wrong : NativeFieldWire.goldExtensionValue terminal.value ≠ ExtensionQuery.evaluate _ terminal.pointValue
      (scalar bundle stage helper dummy (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history)) :
    HelperPublicSourceObligation.coefficients (parameters bundle stage) terminal.value ≠
      (RegistryPublicSourceObligation.query same (SingleOpeningNativeObligation.query runtime world work prepared)).query.fold
        (ConstructedGoldNativeSource.logical bundle stage dummy
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history
          (parameters bundle stage).numVariables.val) := by
  intro correct
  have moved := congrArg (fun values : Fin (parameters bundle stage).width.val → Goldilocks =>
    fun lane : Fin 3 => values (Fin.cast (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1.symm lane)) correct
  change (fun lane : Fin 3 => NativeHelperPacking.coefficients goldilocksBasis (parameters bundle stage).width.val
      (NativeFieldWire.goldExtensionValue terminal.value) (Fin.cast (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1.symm lane)) = _ at moved
  rw [coefficients_cast (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1] at moved
  erw [fold_rewidth (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1] at moved
  rw [query_eq bundle stage helper runtime same world work prepared terminal] at moved
  have accepted : PaddedExtension.element (padding := 0) goldilocksBasis
      ((ExtensionQuery.coefficientsQuery (padding := 0) goldilocksBasis terminal.pointValue).finish
        (PaddedExtension.encode (padding := 0) goldilocksBasis (NativeFieldWire.goldExtensionValue terminal.value))) =
      some (NativeFieldWire.goldExtensionValue terminal.value) := by
    simp only [ExtensionQuery.coefficientsQuery,ite_eq_right (row_nonzero bundle stage helper),ExtensionQuery.Broadcast.finish,
      PaddedExtension.element_encode]
  let table := packed bundle stage helper dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history
  change PaddedExtension.encode (padding := 0) goldilocksBasis (NativeFieldWire.goldExtensionValue terminal.value) =
    (ExtensionQuery.coefficientsQuery (padding := 0) goldilocksBasis terminal.pointValue).query.fold table at moved
  have different := ExtensionQuery.coefficients_false_claim (padding := 0) goldilocksBasis terminal.pointValue table
    (NativeFieldWire.goldExtensionValue terminal.value)
    (PaddedExtension.encode (padding := 0) goldilocksBasis (NativeFieldWire.goldExtensionValue terminal.value)) accepted wrong
  exact different moved


/-- A wrong raw native helper terminal is the actual single-opening false
claim against the original allocated decoder at the complete containing history. -/
theorem terminal_wrong_implies_falseClaim (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (runtime : Context) (same : runtime.parameters = parameters bundle stage) (dummy : Digest) (world : World)
    (work : NativeGoldPcsWorkers.Prepared) (prepared : (run runtime.prefix world).run.1 = .prepared work)
    (terminal : Terminal bundle stage runtime) (history : List Observation)
    {sample : NativeIndexRequest.Result} (sampler : SingleOpeningSamplingReceipt.Receipt runtime world work sample)
    (framed : SingleOpeningAvailability.Framed runtime)
    (responseFits : (SingleOpeningColumnLaw.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (decoded : SingleOpeningChallengeLink.View)
    (parsed : SingleOpeningChallengeLink.parse (SingleOpeningColumnLaw.input sampler world) = some decoded)
    (wrong : NativeFieldWire.goldExtensionValue terminal.value ≠ ExtensionQuery.evaluate _ terminal.pointValue
      (scalar bundle stage helper dummy (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history)) :
    SingleOpeningCausalCoverage.FalseClaim dummy runtime (actualOrigin bundle stage runtime same) decoded history
      (ConstructedGoldArithmeticCalibration.radius stage) := by
  let ref := reference bundle stage runtime
  let refOrigin := ConstructedGoldNativeOpening.origin bundle stage ref
  have compatible := HelperPublicSource.compatible runtime ref (actualOrigin bundle stage runtime same) refOrigin same rfl
    world work prepared dummy history
  have cubeEq : GoldHistoryPublicExtraction.cube ref dummy
      (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history
      (ConstructedGoldArithmeticCalibration.radius stage) (refOrigin.capacityAt ref rfl) (HelperPublicSource.geometry runtime ref same world work prepared) =
      ConstructedGoldNativeSource.logical bundle stage dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history (parameters bundle stage).numVariables.val :=
    ConstructedGoldNativeSource.publicCube_eq_logical bundle stage ref dummy _ runtime.root history
  have encoded : runtime.claimed.val.map NativeFieldRepresentation.goldValue =
      List.ofFn (HelperPublicSourceObligation.coefficients runtime.parameters terminal.value) := by
    rw [terminal.claimed,NativeSharedLookupHelpers.vector_raw,NativeGoldHelper.vector_value]
    rfl
  apply HelperPublicSourceObligation.false_claim runtime ref (actualOrigin bundle stage runtime same) refOrigin same world work prepared
    dummy history _ compatible (ConstructedGoldArithmeticCalibration.radius stage) (ConstructedGoldNativeOpening.radius_small bundle stage ref)
    framed responseFits sample sampler decoded parsed terminal.value encoded
  intro correct
  apply terminal_mismatch bundle stage helper runtime same dummy world work prepared terminal history wrong
  exact correct.trans (congrArg (fun table =>
    (RegistryPublicSourceObligation.query same (SingleOpeningNativeObligation.query runtime world work prepared)).query.fold table) cubeEq)

/-- The terminal is correct or this same actual runtime context enters a real
hash, early-receipt, field or column event in the containing program. -/
theorem terminal_truth_or_covered {A Memory : Type} (bundle : Bundle) (stage : Stage)
    (helper : roleIndex stage = 1 ∨ roleIndex stage = 3) (runtime : Context)
    (same : runtime.parameters = parameters bundle stage) (program : OracleProgram.Program A) (dummy : Digest) (world : World)
    (work : NativeGoldPcsWorkers.Prepared) (prepared : (run runtime.prefix world).run.1 = .prepared work)
    (terminal : Terminal bundle stage runtime) {sample : NativeIndexRequest.Result}
    (sampler : SingleOpeningSamplingReceipt.Receipt runtime world work sample) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (verifierFuel : ℕ) (memory : Memory) (decoded : SingleOpeningChallengeLink.View)
    (parsed : SingleOpeningChallengeLink.parse (SingleOpeningColumnLaw.input sampler world) = some decoded)
    (responseFits : (SingleOpeningColumnLaw.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 runtime choose verifierFuel memory work) :
    NativeFieldWire.goldExtensionValue terminal.value = ExtensionQuery.evaluate _ terminal.pointValue
      (scalar bundle stage helper dummy (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root (run program world).run.2) ∨
    AcceptedSingleProgramCoverage.Covered program world dummy runtime (actualOrigin bundle stage runtime same)
      (ConstructedGoldArithmeticCalibration.radius stage) := by
  classical
  by_cases correct : NativeFieldWire.goldExtensionValue terminal.value = ExtensionQuery.evaluate _ terminal.pointValue
      (scalar bundle stage helper dummy (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root (run program world).run.2)
  · exact Or.inl correct
  · right
    apply AcceptedSingleProgramCoverage.accepted_coverage program world dummy sampler (actualOrigin bundle stage runtime same)
      choose verifierFuel memory decoded parsed responseFits accepted (ConstructedGoldArithmeticCalibration.radius stage)
      (by rw [same,(ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage helper).1])
    exact terminal_wrong_implies_falseClaim bundle stage helper runtime same dummy world work prepared terminal
      (run program world).run.2 sampler accepted.1 responseFits decoded parsed correct

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening
