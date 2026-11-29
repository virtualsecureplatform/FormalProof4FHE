module

public import FormalProof4FHE.HasteBoots.NativeBabyBearColumnChecks
public import FormalProof4FHE.HasteBoots.NativeFieldMatrixLaw
public import FormalProof4FHE.HasteBoots.RectangularBaseProximity
public import FormalProof4FHE.HasteBoots.NativeBrakedownCalibration

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearBatchRandomLaw

open NativeBabyBearColumnChecks (batchRandom view snapshotWord)
open NativeBrakedownParameters (Geometry)
open NativeFields (BabyBear babyBearModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open InputIndexedOracle (World Input law)
open OracleProgram (run)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory

def phase (g : Geometry) (parent : Transcript) :=
  NativePrimeRequest.phase babyBearModulus parent .vector
    (NativeTranscript.utf8 "mw batch random linear test") g.randomCount

/-- Every checked geometry with a BabyBear role's test width has enough
samples for the 36-byte receipt-prefix bound. -/
theorem role_receipt_samples {C : Type} (description : NativeBrakedownParameters.Description C)
    (parameters : NativeBrakedownContext.Parameters C) (g : Geometry)
    (built : NativeBrakedownParameters.build description parameters = some g)
    (role : NativeBrakedownCalibration.Role)
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role) :
    9 ≤ g.randomCount.val := by
  have dimensions := NativeBrakedownParameters.computed_sizes description parameters g built
  have widthBound : 3 ≤ parameters.width.val := by
    rw [width]
    cases role <;> decide
  have rowsBound : 3 ≤ g.rows := by
    rw [dimensions.2.2.2.1]
    simpa using Nat.mul_le_mul (show 1 ≤ (2 : ℕ)^parameters.leftVariables.val from Nat.succ_le_of_lt (Nat.pow_pos (by decide))) widthBound
  rw [dimensions.2.2.2.2.2.2.2.2]
  exact Nat.mul_le_mul rowsBound widthBound

theorem finished_matrix_at_label (g : Geometry) (width fuel : ℕ) (parent : Transcript) (label : Input) (world : World)
    (count : g.randomCount.val = width * g.rows) (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector label g.randomCount) world).run.1 = .finished state next) :
    NativeFieldMatrixLaw.values babyBearModulus fuel width g.rows (NativePrimeRequest.phase babyBearModulus parent .vector label g.randomCount) world =
      some (fun lane row =>
        view (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear))
          (lane.val * g.rows + row.val)) := by
  have vector := NativeFieldVectorLaw.finished_values babyBearModulus fuel g.randomCount.val
    (NativePrimeRequest.prepare parent .vector) label
    world state next finished
  change NativeFieldVectorLaw.values babyBearModulus fuel g.randomCount.val (NativePrimeRequest.phase babyBearModulus parent .vector label g.randomCount) world = _ at vector
  have drawn : NativeFieldVectorLaw.values babyBearModulus fuel (g.rows * width) (NativePrimeRequest.phase babyBearModulus parent .vector label g.randomCount) world =
      some (fun index => ((state.values[index.val]?.getD 0 : ℕ) : BabyBear)) := by
    rw [Nat.mul_comm g.rows width, ← count]
    exact vector
  unfold NativeFieldMatrixLaw.values
  rw [drawn, Option.map_some]
  apply congrArg some
  funext lane row
  rw [NativeFieldMatrixLaw.reshape_apply]
  have length := NativePrimeRequest.finished_length babyBearModulus fuel parent .vector
    label g.randomCount world state next finished
  have bounded : lane.val * g.rows + row.val < state.values.length := by
    rw [length, count]
    have := lane.isLt
    have := row.isLt
    nlinarith
  simp only [view, List.getElem?_map, List.getElem?_eq_getElem bounded, Option.map_some, Option.getD_some,
    NativeFieldRepresentation.babyValue_ofValue]

theorem finished_matrix (g : Geometry) (width fuel : ℕ) (parent : Transcript) (world : World)
    (count : g.randomCount.val = width * g.rows) (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (batchRandom g fuel parent) world).run.1 = .finished state next) :
    NativeFieldMatrixLaw.values babyBearModulus fuel width g.rows (phase g parent) world =
      some (fun lane row =>
        view (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear))
          (lane.val * g.rows + row.val)) :=
  finished_matrix_at_label g width fuel parent (NativeTranscript.utf8 "mw batch random linear test")
    world count state next finished

def firstLanes (rows : ℕ) {width block : ℕ} (enough : block ≤ width) :
    (Fin width → Fin rows → BabyBear) →+ (Fin block → Fin rows → BabyBear) where
  toFun matrix lane := matrix ⟨lane.val, lane.isLt.trans_le enough⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem firstLanes_surjective (rows : ℕ) {width block : ℕ} (enough : block ≤ width) :
    Function.Surjective (firstLanes rows enough) := by
  intro target
  refine ⟨fun lane => if bound : lane.val < block then target ⟨lane.val, bound⟩ else 0, ?_⟩
  funext lane
  change (if bound : lane.val < block then target ⟨lane.val, bound⟩ else 0) = target lane
  rw [dite_eq_left lane.isLt]

/-- A far source rarely yields a nearby random word in the posterior of
a fresh native field request. The event ranges over every completion fuel. -/
theorem eventual_far_source_near_probability {K Cfg S A : Type}
    [Field K] [Algebra BabyBear K] [Fintype K] [DecidableEq K] [SampleableType K]
    (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past) (world : World)
    (g : Geometry) (width coefficientBlocks radius : ℕ) [NeZero coefficientBlocks] [NeZero g.blockWidth]
    (enoughLanes : g.blockWidth ≤ width) (supported : g.height ≤ 26)
    (basis : Module.Basis (Fin g.blockWidth) BabyBear K)
    (parent : Transcript) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (shape : Cfg → BinaryTree.Skeleton)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (hashStart : state.hash = JointHashCache.project (past world).run.2)
    (selected : CausalStreamExposure.firstRead step (past world).run = some (phase g parent).pending.input) :
    let word := snapshotWord g dummy root log
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let scalarCode := ReedSolomon.code (SymbolLift.liftedDomain (K := K) domain) coefficientBlocks
    (radius : ℚ≥0) < (Code.minDist (scalarCode : Set (Fin (2 ^ g.height) → K)) : ℚ≥0) / 3 →
    (¬ ∃ source, CommonSource.RowsIn (BlockCode.code domain coefficientBlocks g.blockWidth) source ∧
      hammingDist word source ≤ radius) →
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (NativeFieldMatrixLaw.values babyBearModulus fuel width g.rows (phase g parent) other).elim False
        (fun matrix => Code.distFromCode
          (ProximityOpening.randomWord basis word (firstLanes g.rows enoughLanes matrix)) scalarCode ≤ radius)} ≤
      (Code.minDist (scalarCode : Set (Fin (2 ^ g.height) → K)) : ENNReal) / (babyBearModulus ^ g.blockWidth) := by
  classical
  intro word domain scalarCode small far
  have fresh := CausalStreamExposure.firstRead_fresh step (past world).run
    (phase g parent).pending.input selected world (phase g parent).consumed.length
  let project := firstLanes g.rows enoughLanes
  let event := fun matrix : Fin g.blockWidth → Fin g.rows → BabyBear =>
    Code.distFromCode (ProximityOpening.randomWord basis word matrix) scalarCode ≤ radius
  let : SampleableType project.ker := SampleableType.ofFintype _
  let : SampleableType (Matrix.rowSpan (BaseMatrixProximity.stack basis word)) := SampleableType.ofFintype _
  let : SampleableType (RowSpanSampling.toSpan (BaseMatrixProximity.stack basis word)).toAddMonoidHom.ker :=
    SampleableType.ofFintype _
  apply (NativeFieldMatrixLaw.eventual_le_uniform replay world NativeBabyBearColumnAuthentication.encoding dummy
    shape state hashStart babyBearModulus (by decide +kernel) width g.rows (phase g parent) fresh
    (fun matrix => event (project matrix))).trans
  rw [UniformImage.uniform_event project (firstLanes_surjective g.rows enoughLanes) event]
  simpa only [event, ProximityOpening.randomWord, NativeFields.babyBear_card, Nat.cast_pow] using
    BaseMatrixProximity.matrix_bound basis domain radius word small far

/-- The rectangular law also covers helper roles whose test matrix has
fewer lanes than the code has symbol coordinates. -/
theorem eventual_rectangular_far_source_probability_at_phase {Cfg S A : Type}
    (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past) (world : World)
    (g : Geometry) (width coefficientBlocks radius : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (positive : 0 < coefficientBlocks) (large : radius < babyBearModulus)
    (small : 3 * radius < 2 ^ g.height - coefficientBlocks + 1)
    (selectedPhase : NativeTranscript.FieldPhase) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (shape : Cfg → BinaryTree.Skeleton)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (hashStart : state.hash = JointHashCache.project (past world).run.2)
    (selected : CausalStreamExposure.firstRead step (past world).run = some selectedPhase.pending.input) :
    let word := snapshotWord g dummy root log
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    (¬ ∃ source, CommonSource.RowsIn code source ∧ hammingDist word source ≤ radius) →
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (NativeFieldMatrixLaw.values babyBearModulus fuel width g.rows selectedPhase other).elim False
        (fun matrix => ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane) word)
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius)} ≤
      ((((2 ^ g.height - coefficientBlocks + 1 : ℕ) : ENNReal) / babyBearModulus)) ^ width := by
  classical
  intro word domain code far
  have fresh := CausalStreamExposure.firstRead_fresh step (past world).run
    selectedPhase.pending.input selected world selectedPhase.consumed.length
  let event := fun matrix : Fin width → Fin g.rows → BabyBear =>
    ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane) word)
      (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius
  let : SampleableType (Submodule.span BabyBear (Set.range (RectangularBaseProximity.stack word))) :=
    SampleableType.ofFintype _
  let : SampleableType (ModuleCodeProximity.toSpan (F := BabyBear)
      (RectangularBaseProximity.stack word)).toAddMonoidHom.ker := SampleableType.ofFintype _
  apply (NativeFieldMatrixLaw.eventual_le_uniform replay world NativeBabyBearColumnAuthentication.encoding dummy
    shape state hashStart babyBearModulus (by decide +kernel) width g.rows selectedPhase fresh event).trans
  apply (show _ ≤ _ from RectangularBaseProximity.matrix_bound_distance domain coefficientBlocks radius width
    positive word (by simpa only [NativeFields.babyBear_card] using large)
    (by simpa only [Fintype.card_fin] using small) far).trans_eq
  simp only [Fintype.card_fin, NativeFields.babyBear_card]

theorem eventual_rectangular_far_source_probability {Cfg S A : Type}
    (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past) (world : World)
    (g : Geometry) (width coefficientBlocks radius : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (positive : 0 < coefficientBlocks) (large : radius < babyBearModulus)
    (small : 3 * radius < 2 ^ g.height - coefficientBlocks + 1)
    (parent : Transcript) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (shape : Cfg → BinaryTree.Skeleton)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (hashStart : state.hash = JointHashCache.project (past world).run.2)
    (selected : CausalStreamExposure.firstRead step (past world).run = some (phase g parent).pending.input) :
    let word := snapshotWord g dummy root log
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    (¬ ∃ source, CommonSource.RowsIn code source ∧ hammingDist word source ≤ radius) →
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (NativeFieldMatrixLaw.values babyBearModulus fuel width g.rows (phase g parent) other).elim False
        (fun matrix => ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane) word)
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius)} ≤
      ((((2 ^ g.height - coefficientBlocks + 1 : ℕ) : ENNReal) / babyBearModulus)) ^ width :=
  eventual_rectangular_far_source_probability_at_phase step replay world g width coefficientBlocks radius
    supported positive large small (phase g parent) dummy root log shape state hashStart selected

/-- Outside the rectangular proximity event, the actual completed random
matrix gives the column-miss budget for the verifier's encoded test. -/
theorem finished_outside_proximity_matching_bound_at_label (g : Geometry)
    (width fuel message coefficientBlocks radius : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth) (count : g.randomCount.val = width * g.rows)
    (parent : Transcript) (label : Input) (world : World) (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector label g.randomCount) world).run.1 = .finished state next)
    (responses : NativeBabyBearColumnChecks.Responses) (raw : List NativeFieldRepresentation.BabyWord)
    (random : responses.random = state.values.map
      (fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear)))
    (encoded : responses.test = NativeBabyBearColumnChecks.encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
    (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    ¬(NativeFieldMatrixLaw.values babyBearModulus fuel width g.rows (NativePrimeRequest.phase babyBearModulus parent .vector label g.randomCount) world).elim False
      (fun matrix => ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane) (snapshotWord g dummy root log))
        (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius) →
    (NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log).card ≤
      2 ^ g.height - (radius + 1) := by
  classical
  intro domain code outside
  rw [finished_matrix_at_label g width fuel parent label world count state next finished, Option.elim_some, ← random] at outside
  obtain ⟨lane, far⟩ := not_forall.mp outside
  exact NativeBabyBearColumnChecks.matchingPositions_card_le_of_far_random_lane g width message coefficientBlocks
    radius supported enough stride responses raw encoded dummy root log lane (lt_of_not_ge far)

theorem finished_outside_proximity_matching_bound (g : Geometry)
    (width fuel message coefficientBlocks radius : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth) (count : g.randomCount.val = width * g.rows)
    (parent : Transcript) (world : World) (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (batchRandom g fuel parent) world).run.1 = .finished state next)
    (responses : NativeBabyBearColumnChecks.Responses) (raw : List NativeFieldRepresentation.BabyWord)
    (random : responses.random = state.values.map
      (fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear)))
    (encoded : responses.test = NativeBabyBearColumnChecks.encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
    (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    ¬(NativeFieldMatrixLaw.values babyBearModulus fuel width g.rows (phase g parent) world).elim False
      (fun matrix => ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane) (snapshotWord g dummy root log))
        (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius) →
    (NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log).card ≤
      2 ^ g.height - (radius + 1) :=
  finished_outside_proximity_matching_bound_at_label g width fuel message coefficientBlocks radius supported enough
    stride count parent (NativeTranscript.utf8 "mw batch random linear test") world state next finished
    responses raw random encoded dummy root log

/-- Rounded-down security exponents for the four exact matrix bounds. -/
def proximityBits : NativeBrakedownCalibration.Role → ℕ
  | .source => 199
  | .helper => 137
  | .finalSource => 207
  | .finalHelper => 157

theorem rectangular_role_precise_rate_le (role : NativeBrakedownCalibration.Role) :
    let height := NativeBrakedownCalibration.height .babyBear role
    let coefficientBlocks := NativeBrakedownCalibration.message .babyBear role
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    ((((2 ^ height - coefficientBlocks + 1 : ℕ) : ENNReal) / babyBearModulus)) ^ width ≤
      (1 : ENNReal) / 2 ^ proximityBits role := by
  have positive : (2 : NNReal) ≠ 0 := by norm_num
  have bound : NativeBrakedownCalibration.proximity .babyBear role ≤
      (1 : NNReal) / 2 ^ proximityBits role := by
    cases role <;> rw [← NNReal.coe_le_coe] <;>
      norm_num [NativeBrakedownCalibration.proximity, RectangularPCSParameters.finiteProximity,
        NativeBrakedownCalibration.prime, NativeFields.babyBearModulus, NativeBrakedownCalibration.testWidth_eq,
        NativeBrakedownCalibration.height_eq, NativeBrakedownCalibration.message_eq,
        NativeBrakedownCalibration.dimensions, PCSParameters.distance, proximityBits]
  have cast := ENNReal.coe_le_coe.mpr bound
  change ((RectangularPCSParameters.finiteProximity babyBearModulus
    (NativeBrakedownCalibration.testWidth .babyBear role) (NativeBrakedownCalibration.height .babyBear role)
    (NativeBrakedownCalibration.message .babyBear role) : NNReal) : ENNReal) ≤ _ at cast
  rw [RectangularPCSParameters.finiteProximity_coe _ _ _ _ (by decide +kernel),
    ENNReal.coe_div (pow_ne_zero _ positive), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] at cast
  exact cast

theorem rectangular_role_rate_le (role : NativeBrakedownCalibration.Role) :
    let height := NativeBrakedownCalibration.height .babyBear role
    let coefficientBlocks := NativeBrakedownCalibration.message .babyBear role
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    ((((2 ^ height - coefficientBlocks + 1 : ℕ) : ENNReal) / babyBearModulus)) ^ width ≤
      (1 : ENNReal) / 2 ^ 137 := by
  have bound := ENNReal.coe_le_coe.mpr (NativeBrakedownCalibration.proximity_babyBear role)
  change ((RectangularPCSParameters.finiteProximity babyBearModulus
    (NativeBrakedownCalibration.testWidth .babyBear role) (NativeBrakedownCalibration.height .babyBear role)
    (NativeBrakedownCalibration.message .babyBear role) : NNReal) : ENNReal) ≤ _ at bound
  rw [RectangularPCSParameters.finiteProximity_coe _ _ _ _ (by decide +kernel)] at bound
  simpa only [RectangularPCSParameters.proximity, PCSParameters.distance, ENNReal.coe_div
    (by positivity : (2 : NNReal)^137 ≠ 0), ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat] using bound

/-- Either deterministic matching-set bound gives the calibrated column
rate. The draw quota is a trusted parameter of this statement. -/
theorem calibrated_matching_draw_rate (role : NativeBrakedownCalibration.Role) (height matching count : ℕ)
    (heightEq : height = NativeBrakedownCalibration.height .babyBear role)
    (quota : 544 ≤ count)
    (sparse :
      matching ≤ NativeBrakedownCalibration.radius .babyBear role +
        (NativeBrakedownCalibration.message .babyBear role - 1) ∨
      matching ≤ 2^height - (NativeBrakedownCalibration.radius .babyBear role + 1)) :
    ((matching : ENNReal) / (2 : ENNReal)^height)^count ≤ (1 : ENNReal)/2^141 := by
  subst height
  let h := NativeBrakedownCalibration.height .babyBear role
  let k := NativeBrakedownCalibration.message .babyBear role
  let r := NativeBrakedownCalibration.radius .babyBear role
  have nearEq : r + (k - 1) = 2^h - (PCSParameters.distance h k - r) := by
    cases role <;> decide +kernel
  have finite := NativeBrakedownCalibration.columns_le .babyBear role count quota
  have cast := ENNReal.coe_le_coe.mpr finite
  change (RectangularPCSParameters.finiteColumns h k count r : ENNReal) ≤
    (((1 : NNReal) / 2^141 : NNReal) : ENNReal) at cast
  rw [RectangularPCSParameters.finiteColumns_coe] at cast
  have nonzero : (2 : NNReal)^141 ≠ 0 := by positivity
  have calibrated : RectangularPCSParameters.columns h k count r ≤ (1 : ENNReal)/2^141 := by
    simpa only [ENNReal.coe_div nonzero, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat] using cast
  apply le_trans _ calibrated
  rcases sparse with near | far
  · have size : matching ≤ 2^h - (PCSParameters.distance h k - r) := near.trans_eq nearEq
    apply le_trans _ (le_max_left _ _)
    unfold PCSParameters.miss
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr size) ((2 : ENNReal)^h)) count
  · apply le_trans _ (le_max_right _ _)
    unfold PCSParameters.miss
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr far) ((2 : ENNReal)^h)) count

end FormalProof4FHE.HasteBoots.NativeBabyBearBatchRandomLaw
