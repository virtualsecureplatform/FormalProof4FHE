module

public import FormalProof4FHE.HasteBoots.NativeBabyBearColumnChecks
public import FormalProof4FHE.HasteBoots.NativeFinalColumnOverlapLifetime
public import FormalProof4FHE.HasteBoots.ScalarLogWork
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

/-- At the first native field request, a low-rank checkpoint rarely admits
an inconsistent matching restriction, over all completion fuels and responses. -/
theorem eventual_low_rank_matching_probability {S A P I : Type} [Fintype P]
    (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past) (world : World)
    (g : Geometry) [NeZero g.blockWidth] (role : NativeBrakedownCalibration.Role)
    (message blocks : ℕ) (supported : g.height ≤ 26) (enough : blocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (parent : Transcript) (label : Input) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (positions : I → P ↪ Fin (2 ^ g.height)) (patterns : ℕ)
    (amplitude : Fin patterns → Fin g.rows → BabyBear)
    (source : I → P → Fin g.rows → Fin g.blockWidth → BabyBear)
    (errors : I → Fin patterns → P → Fin g.blockWidth → BabyBear) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let phase := NativePrimeRequest.phase babyBearModulus parent .vector label g.randomCount
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := fun i => BlockCode.code ((positions i).trans domain) blocks g.blockWidth
    let word := fun i p => snapshotWord g dummy root log (positions i p)
    g.randomCount.val = width * g.rows →
    CausalStreamExposure.firstRead step (past world).run = some phase.pending.input →
    (∀ i, CommonSource.RowsIn (code i) (source i)) →
    (∀ i p r, word i p r = source i p r + ∑ j, amplitude j r • errors i j p) →
    Module.finrank BabyBear (LinearMap.range (LinearMap.pi (fun j => Fintype.linearCombination BabyBear (amplitude j)))) ≤ width - 4 →
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next, ∃ responses : NativeBabyBearColumnChecks.Responses, ∃ raw i,
        (run (NativePrimeRequest.request babyBearModulus fuel parent .vector label g.randomCount) other).run.1 =
          .finished state next ∧
        responses.random = state.values.map (fun n : ℕ => NativeFieldRepresentation.babyOfValue (n : BabyBear)) ∧
        responses.test = NativeBabyBearColumnChecks.encodeResponses g.height message blocks g.blockWidth width raw ∧
        RectangularBaseProximity.consistentWeights (code i) (word i) ≠ ⊤ ∧
        ∀ p, positions i p ∈ NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log} ≤
      1 / (2 : ENNReal)^154 := by
  intro width phase domain code word count selected coded decomp small
  let event := fun matrix : Fin width → Fin g.rows → BabyBear =>
    ∃ i, RectangularBaseProximity.consistentWeights (code i) (word i) ≠ ⊤ ∧
      ∀ lane, StructuredOpening.combine (matrix lane) (word i) ∈ code i
  have fresh := CausalStreamExposure.firstRead_fresh step (past world).run phase.pending.input selected world phase.consumed.length
  let cache := { CheckpointExecution.empty NativeMerkleShapeFamily.shape with
    hash := JointHashCache.project (past world).run.2 }
  apply (measure_mono ?_).trans ((NativeFieldMatrixLaw.eventual_le_uniform replay world
    NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape cache rfl babyBearModulus (by decide +kernel)
    width g.rows phase fresh event).trans ?_)
  · rintro other ⟨fuel, state, next, responses, raw, i, finished, weights, encoded, inconsistent, allMatched⟩
    refine ⟨fuel, ?_⟩
    rw [finished_matrix_at_label g width fuel parent label other count state next finished]
    refine ⟨i, inconsistent, fun lane => ?_⟩
    have fits := NativeBabyBearColumnChecks.matching_subset_random_lanes_coded g width message blocks
      supported enough stride responses raw encoded dummy root log (positions i) allMatched lane
    simpa only [weights] using fits
  · have estimate := RectangularBaseProximity.low_rank_error_family_le code word source patterns errors
      amplitude coded decomp width
    rw [NativeFields.babyBear_card] at estimate
    exact estimate.trans (NativeBrakedownCalibration.babyBear_low_rank_field_charge role _ small)

open scoped Classical in
/-- At the final height, counting every subset bounds inconsistent matching for arbitrary row rank. -/
theorem eventual_final_inconsistent_matching_probability {S A : Type}
    (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past) (world : World)
    (g : Geometry) [NeZero g.blockWidth] (role : NativeBrakedownCalibration.Role)
    (message blocks : ℕ) (supported : g.height ≤ 26) (enough : blocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (parent : Transcript) (label : Input) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (finalHeight : g.height = 5) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let phase := NativePrimeRequest.phase babyBearModulus parent .vector label g.randomCount
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let positions := fun i : Finset (Fin (2 ^ g.height)) => Function.Embedding.subtype (fun p => p ∈ i)
    let code := fun i => BlockCode.code ((positions i).trans domain) blocks g.blockWidth
    let word := fun i p => snapshotWord g dummy root log (positions i p)
    g.randomCount.val = width * g.rows →
    CausalStreamExposure.firstRead step (past world).run = some phase.pending.input →
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next, ∃ responses : NativeBabyBearColumnChecks.Responses, ∃ raw i,
        (run (NativePrimeRequest.request babyBearModulus fuel parent .vector label g.randomCount) other).run.1 =
          .finished state next ∧
        responses.random = state.values.map (fun n : ℕ => NativeFieldRepresentation.babyOfValue (n : BabyBear)) ∧
        responses.test = NativeBabyBearColumnChecks.encodeResponses g.height message blocks g.blockWidth width raw ∧
        ¬CommonSource.RowsIn (code i) (word i) ∧
        ∀ p, positions i p ∈ NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log} ≤
      1 / (2 : ENNReal)^153 := by
  classical
  intro width phase domain positions code word count selected
  let event := fun matrix : Fin width → Fin g.rows → BabyBear =>
    ∃ i, ¬CommonSource.RowsIn (code i) (word i) ∧
      ∀ lane, StructuredOpening.combine (matrix lane) (word i) ∈ code i
  have fresh := CausalStreamExposure.firstRead_fresh step (past world).run phase.pending.input selected world phase.consumed.length
  let cache := { CheckpointExecution.empty NativeMerkleShapeFamily.shape with
    hash := JointHashCache.project (past world).run.2 }
  apply (measure_mono ?_).trans ((NativeFieldMatrixLaw.eventual_le_uniform replay world
    NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape cache rfl babyBearModulus (by decide +kernel)
    width g.rows phase fresh event).trans ?_)
  · rintro other ⟨fuel, state, next, responses, raw, i, finished, weights, encoded, inconsistent, allMatched⟩
    refine ⟨fuel, ?_⟩
    rw [finished_matrix_at_label g width fuel parent label other count state next finished]
    refine ⟨i, inconsistent, fun lane => ?_⟩
    have fits := NativeBabyBearColumnChecks.matching_subset_random_lanes_coded g width message blocks
      supported enough stride responses raw encoded dummy root log (positions i) allMatched lane
    simpa only [weights] using fits
  · let family : Finset (Finset (Fin (2 ^ g.height))) := Finset.univ.filter fun i =>
      ¬CommonSource.RowsIn (code i) (word i)
    let passes := fun (i : Finset (Fin (2 ^ g.height))) (matrix : Fin width → Fin g.rows → BabyBear) =>
      ∀ lane, StructuredOpening.combine (matrix lane) (word i) ∈ code i
    have eqn : event = fun matrix => ∃ i ∈ family, passes i matrix := by
      funext matrix
      simp [event, family, passes]
    rw [eqn]
    apply (prEvent_exists_finset_le family _ passes).trans
    calc
      _ ≤ ∑ _i ∈ family, ((1 : ENNReal) / Fintype.card BabyBear)^width := by
        apply Finset.sum_le_sum
        intro i hi
        exact RectangularBaseProximity.inconsistent_matrix_probability_le (code i) (word i) width
          (Finset.mem_filter.mp hi).2
      _ ≤ (2 : ENNReal)^32 * (1 / Fintype.card BabyBear)^width := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul' ?_ le_rfl
        have size := Finset.card_le_univ family
        rw [Fintype.card_finset, Fintype.card_fin] at size
        have columns : 2 ^ g.height = 32 := by rw [finalHeight]; decide
        have numeric := size.trans_eq (congrArg (fun n : ℕ => 2 ^ n) columns)
        exact_mod_cast numeric
      _ ≤ 1 / (2 : ENNReal)^153 := by
        rw [NativeFields.babyBear_card]
        have numeric : (2 : NNReal)^32 * (1 / (babyBearModulus : NNReal))^width ≤ 1 / (2 : NNReal)^153 := by
          cases role <;> rw [← NNReal.coe_le_coe] <;>
            norm_num [width, NativeBrakedownCalibration.testWidth, NativeBrakedownCalibration.codeWidth, babyBearModulus]
        simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_div (by norm_num [babyBearModulus] : (babyBearModulus : NNReal) ≠ 0),
          ENNReal.coe_div (by positivity : (2 : NNReal)^153 ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_one,
          ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr numeric

open scoped Classical in
/-- On a fresh index request all alternative tables for the fixed checkpoint
share one ordered-draw budget, even when selected after the draw. -/
theorem final_alternative_at_first_index {S A Row : Type} [Fintype Row] {m b : ℕ}
    (step : S → OracleMachine.Command S A) {past : World → NativeTranscript.Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (world : World) (parent : Transcript) (label : Input)
    (domain count : NativeUsizeMessage.Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 32) (quota : count.val = 128)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput parent label domain count))
    (nodes : Fin 32 ↪ BabyBear) (raw : Fin 32 → Row → Fin b → BabyBear)
    (reference : Row → Fin m → Fin b → BabyBear) (a bits : ℕ)
    (configuration : (m = 2 ∧ a = 22 ∧ bits = 195) ∨ (m = 8 ∧ a = 24 ∧ bits = 139))
    (close : a ≤ (Finset.univ.filter (fun p => ∀ r, BlockEncoder.encode nodes (reference r) p = raw p r)).card) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (NativeIndexFirstReadLaw.values 5 parent label domain count other).elim False
        (fun draw => ∃ t : Row → Fin m → Fin b → BabyBear, t ≠ reference ∧
          ∀ j r, BlockEncoder.encode nodes (t r) (draw j) = raw (draw j) r)} ≤ 1 / (2 : ENNReal)^bits := by
  rw [NativeIndexFirstReadLaw.conditional_uniform step replay world 5 parent label domain count valid power selected]
  rw [quota]
  rcases configuration with source | ⟨rfl, rfl, rfl⟩
  · exact NativeBrakedownCalibration.babyBear_final_alternative_probability nodes raw reference a bits (Or.inl source) close
  · exact NativeBrakedownCalibration.final_helper_alternative_probability nodes raw reference close

/-- Ambiguity of a dimension-eight table on one ordered final-helper draw. -/
def sharedIndexAmbiguity {Row : Type} {b : ℕ} (nodes : Fin 32 ↪ BabyBear)
    (draw : NativeFinalColumnOverlap.Draw) : Prop :=
  ∃ x y : Row → Fin 8 → Fin b → BabyBear, x ≠ y ∧
    ∀ j r, BlockEncoder.encode nodes (x r) (draw j) = BlockEncoder.encode nodes (y r) (draw j)

private theorem shared_index_ambiguity_uniform {Row : Type} {b : ℕ} (nodes : Fin 32 ↪ BabyBear) :
    Pr{let draw ← $ᵗ NativeFinalColumnOverlap.Draw}[sharedIndexAmbiguity (Row := Row) (b := b) nodes draw] ≤
      1 / (2 : ENNReal)^258 := by
  classical
  apply (prEvent_mono _ _ (fun draw => (Finset.univ.image draw).card ≤ 7) ?_).trans
  · exact NativeFinalColumnOverlapLifetime.final_support_at_most_seven
  · rintro draw ⟨x, y, different, same⟩
    by_contra! large
    obtain ⟨basis, sub, size⟩ := Finset.exists_subset_card_eq (show 8 ≤ (Finset.univ.image draw).card by omega)
    apply different
    apply (ResponseCoefficients.existsUnique_source_on_columns nodes basis
      (fun p r => BlockEncoder.encode nodes (y r) p) size).unique _ (fun _ _ _ => rfl)
    intro p hp r
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (sub hp)
    exact same j r

open scoped Classical in
/-- Even tables selected after a shared final-helper index read coincide if
their encoded rows agree on eight distinct sampled positions. -/
theorem final_helper_shared_index_ambiguity {S A Row : Type} {b : ℕ}
    (step : S → OracleMachine.Command S A) {past : World → NativeTranscript.Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (world : World) (parent : Transcript) (label : Input)
    (domain count : NativeUsizeMessage.Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 32) (quota : count.val = 128)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput parent label domain count))
    (nodes : Fin 32 ↪ BabyBear) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (NativeIndexFirstReadLaw.values 5 parent label domain count other).elim False
        (fun draw => ∃ x y : Row → Fin 8 → Fin b → BabyBear, x ≠ y ∧
          ∀ j r, BlockEncoder.encode nodes (x r) (draw j) = BlockEncoder.encode nodes (y r) (draw j))} ≤
      1 / (2 : ENNReal)^258 := by
  classical
  rw [NativeIndexFirstReadLaw.conditional_uniform step replay world 5 parent label domain count valid power selected, quota]
  exact shared_index_ambiguity_uniform nodes

/-- Across an entire oracle program, shared-index ambiguity at any first read
is charged once per observed request. -/
theorem final_helper_shared_index_ambiguity_lifetime {A Row : Type} {b : ℕ}
    (program : OracleProgram.Program A) (nodes : Fin 32 ↪ BabyBear) :
    law {world | ∃ position, NativeFinalColumnOverlapLifetime.firstReadTest
      (sharedIndexAmbiguity (Row := Row) (b := b) nodes)
      (OracleProgram.runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * (1 / (2 : ENNReal)^258) ∂law :=
  NativeFinalColumnOverlapLifetime.first_read_test_lifetime program _ _ (shared_index_ambiguity_uniform nodes)

/-- The two tables fit the same checkpoint on their respective ordered draws. -/
def distinctFinalHelperFits {Row : Type} {b : ℕ} (nodes : Fin 32 ↪ BabyBear)
    (raw : Fin 32 → Row → Fin b → BabyBear) (first second : NativeFinalColumnOverlap.Draw) : Prop :=
  ∃ x y : Row → Fin 8 → Fin b → BabyBear, y ≠ x ∧
    (∀ j r, BlockEncoder.encode nodes (x r) (first j) = raw (first j) r) ∧
    ∀ j r, BlockEncoder.encode nodes (y r) (second j) = raw (second j) r

private theorem final_helper_forward_of_reference {Row : Type} [Fintype Row] {b : ℕ}
    (nodes : Fin 32 ↪ BabyBear) (raw : Fin 32 → Row → Fin b → BabyBear)
    (first : NativeFinalColumnOverlap.Draw) (threshold bits : ℕ)
    (capacity : 8 ≤ threshold)
    (bound : ∀ ref : Row → Fin 8 → Fin b → BabyBear,
      (∀ j r, BlockEncoder.encode nodes (ref r) (first j) = raw (first j) r) →
      Pr{let draw ← $ᵗ NativeFinalColumnOverlap.Draw}[∃ y : Row → Fin 8 → Fin b → BabyBear, y ≠ ref ∧
        ∀ j r, BlockEncoder.encode nodes (y r) (draw j) = raw (draw j) r] ≤ 1 / (2 : ENNReal)^bits)
    (large : threshold ≤ (Finset.univ.image first).card) :
    Pr{let second ← $ᵗ NativeFinalColumnOverlap.Draw}[distinctFinalHelperFits nodes raw first second] ≤
      1 / (2 : ENNReal)^bits := by
  classical
  let support := Finset.univ.image first
  obtain ⟨basis, sub, size⟩ := Finset.exists_subset_card_eq (show 8 ≤ support.card by exact capacity.trans large)
  obtain ⟨reference, _, unique⟩ := ResponseCoefficients.existsUnique_source_on_columns nodes basis raw size
  let fits := fun (x : Row → Fin 8 → Fin b → BabyBear) => ∀ j r, BlockEncoder.encode nodes (x r) (first j) = raw (first j) r
  have identify x (hit : fits x) : x = reference := by
    apply unique
    intro p hp r
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (sub hp)
    exact hit j r
  by_cases found : fits reference
  · apply (prEvent_mono _ _ _ ?_).trans (bound reference found)
    rintro second ⟨x, y, distinct, xFits, yFits⟩
    exact ⟨y, identify x xFits ▸ distinct, yFits⟩
  · rw [prEvent_congr _ _ (fun _ => False) (fun _ => iff_false_intro (by
        rintro ⟨x, _, _, hit, _⟩
        exact found (identify x hit ▸ hit))), prEvent_false]
    exact zero_le


private theorem final_helper_forward_uniform_of_count {Row : Type} [Fintype Row] {b : ℕ}
    (nodes : Fin 32 ↪ BabyBear) (raw : Fin 32 → Row → Fin b → BabyBear)
    (first : NativeFinalColumnOverlap.Draw) (threshold extra bits : ℕ)
    (capacity : 8 ≤ threshold) (room : 32 ≤ threshold + extra + 1)
    (counted : NativeBrakedownCalibration.alternativeDrawCount 8 threshold extra * 2^bits ≤ 32^128)
    (large : threshold ≤ (Finset.univ.image first).card) :
    Pr{let second ← $ᵗ NativeFinalColumnOverlap.Draw}[distinctFinalHelperFits nodes raw first second] ≤
      1 / (2 : ENNReal)^bits := by
  classical
  apply final_helper_forward_of_reference nodes raw first threshold bits capacity _ large
  intro reference found
  have packed := ResponseCoefficients.any_alternative_draw_probability_le nodes raw reference Finset.univ
    threshold extra 128 (by simp) (by simpa using room) (by
      apply large.trans (Finset.card_le_card ?_)
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact found j)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, true_and] at packed
  exact packed.trans (ResponseCoefficients.alternative_count_probability_le 32 8 threshold extra 128 bits
    (by decide) counted)

private theorem final_helper_22_forward_uniform {Row : Type} [Fintype Row] {b : ℕ}
    (nodes : Fin 32 ↪ BabyBear) (raw : Fin 32 → Row → Fin b → BabyBear)
    (first : NativeFinalColumnOverlap.Draw) (large : 22 ≤ (Finset.univ.image first).card) :
    Pr{let second ← $ᵗ NativeFinalColumnOverlap.Draw}[distinctFinalHelperFits nodes raw first second] ≤
      1 / (2 : ENNReal)^116 := by
  classical
  apply final_helper_forward_of_reference nodes raw first 22 116 (by decide) _ large
  intro ref found
  apply NativeBrakedownCalibration.final_helper_22_alternative_probability
  apply large.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact found j

/-- Minimum first-draw support covered by the interpolation count at
the given descendant key length. -/
def finalHelperForwardThreshold (bytes : ℕ) : ℕ :=
  if 2^56 ≤ bytes then 18 else if 2^48 ≤ bytes then 19 else
  if 2^39 ≤ bytes then 20 else if 2^30 ≤ bytes then 21 else if 2^12 ≤ bytes then 22 else 23

private theorem final_helper_count_18 :
    NativeBrakedownCalibration.alternativeDrawCount 8 18 13 * 2^72 ≤ 32^128 := by
  norm_num [NativeBrakedownCalibration.alternativeDrawCount, Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]

private theorem final_helper_count_19 :
    NativeBrakedownCalibration.alternativeDrawCount 8 19 12 * 2^80 ≤ 32^128 := by
  norm_num [NativeBrakedownCalibration.alternativeDrawCount, Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]

private theorem final_helper_count_20 :
    NativeBrakedownCalibration.alternativeDrawCount 8 20 11 * 2^89 ≤ 32^128 := by
  norm_num [NativeBrakedownCalibration.alternativeDrawCount, Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]

private theorem final_helper_count_21 :
    NativeBrakedownCalibration.alternativeDrawCount 8 21 10 * 2^98 ≤ 32^128 := by
  norm_num [NativeBrakedownCalibration.alternativeDrawCount, Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]

private theorem final_helper_count_23 :
    NativeBrakedownCalibration.alternativeDrawCount 8 23 8 * 2^118 ≤ 32^128 := by
  norm_num [NativeBrakedownCalibration.alternativeDrawCount, Finset.sum_range_succ,
    Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]

open scoped Classical in
/-- At the first read of the descendant index, its prefix fixes a first draw
and a checkpoint word. Twenty-three distinct first positions suffice to
bound disagreement even outside the final-helper decoding radius. -/
theorem final_helper_forward_pair_at_first_index {S A Row : Type} [Fintype Row] {b : ℕ}
    (step : S → OracleMachine.Command S A) {past : World → NativeTranscript.Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (world : World) (parent : Transcript) (label : Input)
    (domain count : NativeUsizeMessage.Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 32) (quota : count.val = 128)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput parent label domain count))
    (nodes : Fin 32 ↪ BabyBear) (raw : Fin 32 → Row → Fin b → BabyBear)
    (first : NativeFinalColumnOverlap.Draw) (large : 23 ≤ (Finset.univ.image first).card) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (NativeIndexFirstReadLaw.values 5 parent label domain count other).elim False
        (fun second => ∃ x y : Row → Fin 8 → Fin b → BabyBear, y ≠ x ∧
          (∀ j r, BlockEncoder.encode nodes (x r) (first j) = raw (first j) r) ∧
          ∀ j r, BlockEncoder.encode nodes (y r) (second j) = raw (second j) r)} ≤
        1 / (2 : ENNReal)^118 := by
  classical
  rw [NativeIndexFirstReadLaw.conditional_uniform step replay world 5 parent label domain count valid power selected, quota]
  exact final_helper_forward_uniform_of_count nodes raw first 23 8 118 (by decide) (by decide) final_helper_count_23 large

open OracleProgram (Program runPrefix) in
private theorem packet_test_le_logged_bytes {A : Type}
    (program : Program A) (test : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → (Fin 128 → Fin 32) → Prop) (price : ENNReal)
    (priced : ∀ packet key, Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[test packet key draw] ≤ (key.length : ENNReal) * price) :
    law {world | ∃ first early,
      CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix first program world).run = some early ∧
      test (runPrefix first program world).run early (NativeFinalColumnOverlapLifetime.nativeDraw early world)} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * price ∂law := by
  let event := fun first => {world |
    NativeFinalColumnOverlapLifetime.firstReadPacketTest test (runPrefix first program world).run world}
  let score := fun packet : (Program A ⊕ A) × List NativeTranscript.Observation =>
    (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal) * price
  have included : {world | ∃ first early,
      CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix first program world).run = some early ∧
      test (runPrefix first program world).run early (NativeFinalColumnOverlapLifetime.nativeDraw early world)} ⊆
      ⋃ first, event first := by
    rintro world ⟨first, early, chosen, hit⟩
    exact Set.mem_iUnion.mpr ⟨first, by
      simpa only [event, Set.mem_ofPred_eq, NativeFinalColumnOverlapLifetime.firstReadPacketTest, chosen,
        Option.elim_some] using hit⟩
  refine (measure_mono included).trans ((measure_iUnion_le _).trans ?_)
  have each (first : ℕ) : law (event first) ≤ ∫⁻ world, score (runPrefix first program world).run ∂law := by
    apply OracleFiberOuterBound.score_bound (OracleProgram.prefix_replay first program) (event first) score
    intro world
    let packet := (runPrefix first program world).run
    rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay first program) world
      (fun other => NativeFinalColumnOverlapLifetime.firstReadPacketTest test (runPrefix first program other).run other)
      (fun other => NativeFinalColumnOverlapLifetime.firstReadPacketTest test packet other)
      (by intro other same; rw [same])]
    change (law[|{other | (runPrefix first program other).run = packet}])
      {other | NativeFinalColumnOverlapLifetime.firstReadPacketTest test packet other} ≤ score packet
    cases read : CausalStreamExposure.firstRead OracleProgramMachine.step packet with
    | none =>
      simp [NativeFinalColumnOverlapLifetime.firstReadPacketTest, read]
    | some early =>
      simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, read, Option.elim_some,
        score, ScalarEquationWork.selectedBytes]
      rw [NativeFinalColumnOverlapLifetime.raw_conditional program first world early read (test packet early)]
      exact priced packet early
  refine (ENNReal.tsum_le_tsum each).trans ?_
  rw [← lintegral_tsum (fun first =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay first program) score).aemeasurable)]
  apply lintegral_mono
  intro world
  simp only [score, ENNReal.tsum_mul_right]
  exact mul_le_mul' (ScalarLogWork.program_bytes program world) le_rfl

open OracleProgram (Program runPrefix) in
/-- For a descendant key carrying a full 1024-byte receipt, the forward
support threshold decreases with key length at the same per-byte rate.
The prefix selects both the earlier draw and the frozen checkpoint word. -/
theorem final_helper_forward_pair_le_logged_bytes {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (nodes : Fin 32 ↪ BabyBear)
    (first : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → NativeFinalColumnOverlap.Draw)
    (raw : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Fin 32 → Row → Fin b → BabyBear) :
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      1024 ≤ key.length ∧ finalHelperForwardThreshold key.length ≤ (Finset.univ.image (first packet key)).card ∧
      distinctFinalHelperFits nodes (raw packet key) (first packet key)
        (NativeFinalColumnOverlapLifetime.nativeDraw key world)} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  apply packet_test_le_logged_bytes program (fun packet key second => 1024 ≤ key.length ∧
    finalHelperForwardThreshold key.length ≤ (Finset.univ.image (first packet key)).card ∧ distinctFinalHelperFits nodes (raw packet key) (first packet key) second)
  intro packet key
  by_cases long : 1024 ≤ key.length
  · by_cases large : finalHelperForwardThreshold key.length ≤ (Finset.univ.image (first packet key)).card
    · simp only [long, large, true_and]
      have tier (bits exponent : ℕ) (size : 2^exponent ≤ key.length) (sum : exponent + bits = 128) :
          1 / (2 : ENNReal)^bits ≤ (key.length : ENNReal) * (1 / (2 : ENNReal)^128) := by
        have num : 1 / (2 : NNReal)^bits ≤ 2^exponent * (1 / (2 : NNReal)^128) := by
          rw [← sum, pow_add, ← mul_div_assoc, mul_one]
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have rate := ENNReal.coe_le_coe.mpr num
        simp only [ENNReal.coe_mul, ENNReal.coe_div (by positivity : (2 : NNReal)^bits ≠ 0),
          ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
        exact rate.trans (mul_le_mul' (by exact_mod_cast size) le_rfl)
      unfold finalHelperForwardThreshold at large
      split at large
      · exact (final_helper_forward_uniform_of_count nodes _ _ 18 13 72 (by decide) (by decide) final_helper_count_18 large).trans
          (tier 72 56 (by assumption) rfl)
      split at large
      · exact (final_helper_forward_uniform_of_count nodes _ _ 19 12 80 (by decide) (by decide) final_helper_count_19 large).trans
          (tier 80 48 (by assumption) rfl)
      split at large
      · exact (final_helper_forward_uniform_of_count nodes _ _ 20 11 89 (by decide) (by decide) final_helper_count_20 large).trans
          (tier 89 39 (by assumption) rfl)
      split at large
      · exact (final_helper_forward_uniform_of_count nodes _ _ 21 10 98 (by decide) (by decide) final_helper_count_21 large).trans
          (tier 98 30 (by assumption) rfl)
      split at large
      · exact (final_helper_22_forward_uniform nodes _ _ large).trans
          (tier 116 12 (by assumption) rfl)
      · exact (final_helper_forward_uniform_of_count nodes _ _ 23 8 118 (by decide) (by decide) final_helper_count_23 large).trans
          (tier 118 10 long rfl)
    · simp only [large, false_and, and_false, prEvent_false, zero_le]
  · simp only [long, false_and, prEvent_false, zero_le]

open scoped Classical in
/-- Uniform final-helper draws rarely fit any table having at most sixteen
complete agreements, even if the table is chosen after seeing the draw. -/
private theorem final_helper_small_fit_probability {Row : Type} [Fintype Row] {b : ℕ}
    (nodes : Fin 32 ↪ BabyBear) (word : Fin 32 → Row → Fin b → BabyBear) :
    let agrees := fun (t : Row → Fin 8 → Fin b → BabyBear) => Finset.univ.filter fun p =>
      ∀ r, BlockEncoder.encode nodes (t r) p = word p r
    Pr{let draw ← $ᵗ NativeFinalColumnOverlap.Draw}[∃ t, (agrees t).card ≤ 15 ∧ ∀ j, draw j ∈ agrees t] ≤
      2 * (1 / (2 : ENNReal)^128) := by
  classical
  intro agrees
  let ref : Row → Fin 8 → Fin b → BabyBear := 0
  let tables := (Finset.univ.erase ref).filter fun t => (agrees t).card ≤ 15
  let sample := ($ᵗ NativeFinalColumnOverlap.Draw : ProbComp _)
  let hits := fun (t : Row → Fin 8 → Fin b → BabyBear) (draw : NativeFinalColumnOverlap.Draw) => ∀ j, draw j ∈ agrees t
  have packed := ResponseCoefficients.alternative_draw_probability_le nodes Finset.univ word ref tables
    (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl) agrees
    (fun _ _ => Finset.subset_univ _) (fun _ _ _ hp => (Finset.mem_filter.mp hp).2)
    7 128 (by decide) (fun _ ht => (Finset.mem_filter.mp ht).2)
  simp only [Finset.card_univ, Fintype.card_fin] at packed
  have one : Pr{let draw ← sample}[(agrees ref).card ≤ 15 ∧ hits ref draw] ≤ 1 / (2 : ENNReal)^128 := by
    by_cases small : (agrees ref).card ≤ 15
    · simp only [small, true_and, hits, sample, ColumnOpening.probability_all_draws_in, Fintype.card_fin]
      apply (pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr small) _) 128).trans
      have num : ((15 : NNReal)/32)^128 ≤ 1/2^128 := by rw [← NNReal.coe_le_coe]; norm_num
      simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_one,
        Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr num
    · simp [small]
  apply (prEvent_mono sample _ (fun draw => ((agrees ref).card ≤ 15 ∧ hits ref draw) ∨ ∃ t ∈ tables, hits t draw) ?_).trans
  · apply (prEvent_or_le _ _ _).trans ((add_le_add one packed).trans ?_)
    let weight := fun d : ℕ => (32 : ℕ).choose 8 / (8+d).choose 8
    have sumBound : (∑ d ∈ Finset.range 8, ((((32 : ℕ).choose 8 - (agrees ref).card.choose 8) / (8+d).choose 8 : ℕ) : ENNReal) *
        (((8+d : ℕ) : ENNReal) / 32)^128) ≤
        ∑ d ∈ Finset.range 8, (weight d : ENNReal) * (((8+d : ℕ) : ENNReal) / 32)^128 := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul' (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le _ _))) le_rfl
    apply (add_le_add le_rfl (add_le_add le_rfl sumBound)).trans
    have num : 1/(2 : NNReal)^128 + (((32 : ℕ).choose 7 : NNReal) * ((7 : NNReal)/32)^128 +
        ∑ d ∈ Finset.range 8, (weight d : NNReal) * (((8+d : ℕ) : NNReal)/32)^128) ≤ 2 * (1/2^128) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [← NNReal.coe_le_coe]
      norm_num [weight, Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]
    simpa only [ENNReal.coe_add, ENNReal.coe_div (by positivity : (2 : NNReal)^118 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0), ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
      ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum, ENNReal.coe_natCast,
      ENNReal.coe_one, Nat.reduceSub, Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr num
  · rintro draw ⟨t, small, hit⟩
    by_cases eq : t = ref
    · exact Or.inl (eq ▸ And.intro small hit)
    · exact Or.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨eq, Finset.mem_univ _⟩, small⟩, hit⟩

open scoped Classical in
theorem final_helper_sparse_fit_probability {Row : Type} [Fintype Row] {b : ℕ}
    (nodes : Fin 32 ↪ BabyBear) (word : Fin 32 → Row → Fin b → BabyBear) :
    let agrees := fun (t : Row → Fin 8 → Fin b → BabyBear) => Finset.univ.filter fun p =>
      ∀ r, BlockEncoder.encode nodes (t r) p = word p r
    Pr{let draw ← $ᵗ NativeFinalColumnOverlap.Draw}[∃ t, (agrees t).card ≤ 16 ∧ ∀ j, draw j ∈ agrees t] ≤
      11 * (1 / (2 : ENNReal)^128) := by
  classical
  intro agrees
  let peak := Finset.univ.filter fun t => (agrees t).card = 16
  have card := ResponseCoefficients.sixteen_column_table_count nodes word peak agrees
    (fun _ ht => (Finset.mem_filter.mp ht).2)
    (fun _ _ _ hp => (Finset.mem_filter.mp hp).2)
  let sample := ($ᵗ NativeFinalColumnOverlap.Draw : ProbComp _)
  let hit := fun t (draw : NativeFinalColumnOverlap.Draw) => ∀ j, draw j ∈ agrees t
  have high : Pr{let draw ← sample}[∃ t ∈ peak, hit t draw] ≤
      9 * (1 / (2 : ENNReal)^128) := by
    apply (prEvent_exists_finset_le_card_mul peak sample hit (ε := 1 / (2 : ENNReal)^128) ?_).trans
      (mul_le_mul' (Nat.cast_le.mpr card) le_rfl)
    intro t ht
    simp only [sample, hit, ColumnOpening.probability_all_draws_in, Fintype.card_fin,
      show (agrees t).card = 16 from (Finset.mem_filter.mp ht).2]
    have num : ((16 : NNReal)/32)^128 ≤ 1/2^128 := by rw [← NNReal.coe_le_coe]; norm_num
    simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_one,
      Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr num
  apply (prEvent_mono sample _ (fun draw => (∃ t, (agrees t).card ≤ 15 ∧ hit t draw) ∨
    ∃ t ∈ peak, hit t draw) ?_).trans
  · apply (prEvent_or_le _ _ _).trans ((add_le_add (final_helper_small_fit_probability nodes word) high).trans ?_)
    rw [← add_mul]
    norm_num
  · rintro draw ⟨t, cap, fits⟩
    by_cases small : (agrees t).card ≤ 15
    · exact Or.inl ⟨t, small, fits⟩
    · exact Or.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, fits⟩

open scoped Classical in
theorem final_helper_seventeen_fit_probability {Row : Type} [Fintype Row] {b : ℕ}
    (nodes : Fin 32 ↪ BabyBear) (word : Fin 32 → Row → Fin b → BabyBear) :
    let agrees := fun (t : Row → Fin 8 → Fin b → BabyBear) => Finset.univ.filter fun p =>
      ∀ r, BlockEncoder.encode nodes (t r) p = word p r
    Pr{let draw ← $ᵗ NativeFinalColumnOverlap.Draw}[∃ t, (agrees t).card ≤ 17 ∧ ∀ j, draw j ∈ agrees t] ≤
      9391 * (1 / (2 : ENNReal)^128) := by
  classical
  intro agrees
  let peak := Finset.univ.filter fun t => (agrees t).card = 17
  have card := ResponseCoefficients.seventeen_column_table_count nodes word peak agrees
    (fun _ ht => (Finset.mem_filter.mp ht).2)
    (fun _ _ _ hp => (Finset.mem_filter.mp hp).2)
  let sample := ($ᵗ NativeFinalColumnOverlap.Draw : ProbComp _)
  let hit := fun t (draw : NativeFinalColumnOverlap.Draw) => ∀ j, draw j ∈ agrees t
  have high : Pr{let draw ← sample}[∃ t ∈ peak, hit t draw] ≤
      4 * ((17 : ENNReal)/32)^128 := by
    apply (prEvent_exists_finset_le_card_mul peak sample hit (ε := ((17 : ENNReal)/32)^128) ?_).trans
      (mul_le_mul' (Nat.cast_le.mpr card) le_rfl)
    intro t ht
    simp only [sample, hit, ColumnOpening.probability_all_draws_in, Fintype.card_fin,
      show (agrees t).card = 17 from (Finset.mem_filter.mp ht).2]
    exact le_rfl
  apply (prEvent_mono sample _ (fun draw => (∃ t, (agrees t).card ≤ 16 ∧ hit t draw) ∨
    ∃ t ∈ peak, hit t draw) ?_).trans
  · apply (prEvent_or_le _ _ _).trans ((add_le_add (final_helper_sparse_fit_probability nodes word) high).trans ?_)
    have num : 11 * (1 / (2 : NNReal)^128) + 4 * ((17 : NNReal)/32)^128 ≤ 9391 * (1/2^128) := by
      rw [← NNReal.coe_le_coe]
      norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
      ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0), ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
      ENNReal.coe_one] using ENNReal.coe_le_coe.mpr num
  · rintro draw ⟨t, cap, fits⟩
    by_cases small : (agrees t).card ≤ 16
    · exact Or.inl ⟨t, small, fits⟩
    · exact Or.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, fits⟩

open scoped Classical in
noncomputable def finalHelperAgreements {Row : Type} [Fintype Row] {b : ℕ}
    (nodes : Fin 32 ↪ BabyBear) (word : Fin 32 → Row → Fin b → BabyBear)
    (table : Row → Fin 8 → Fin b → BabyBear) : Finset (Fin 32) :=
  Finset.univ.filter fun p => ∀ r, BlockEncoder.encode nodes (table r) p = word p r

open OracleProgram (Program runPrefix) in
/-- At the first read of a long helper key, charge the sparse-fit probability to that key.
The candidate word can depend on the complete execution prefix. -/
theorem first_read_seventeen_fit_price {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (world : World) (key : Input) (first : ProgramFirstStreamRead.First program world key)
    (long : 9391 ≤ key.length) (nodes : Fin 32 ↪ BabyBear)
    (word : ((Program A ⊕ A) × List NativeTranscript.Observation) → Fin 32 → Row → Fin b → BabyBear) :
    let packet := (runPrefix first.position program world).run
    let agrees := finalHelperAgreements nodes (word packet)
    (law[|{other | (runPrefix first.position program other).run = packet}])
      {other | ∃ t, (agrees t).card ≤ 17 ∧ ∀ j, NativeFinalColumnOverlapLifetime.nativeDraw key other j ∈ agrees t} ≤
        (key.length : ENNReal) * (1 / (2 : ENNReal)^128) := by
  intro packet agrees
  let test := fun draw : NativeFinalColumnOverlap.Draw => ∃ t, (agrees t).card ≤ 17 ∧ ∀ j, draw j ∈ agrees t
  exact (NativeFinalColumnOverlapLifetime.raw_conditional program first.position world key first.selected test).le.trans
    ((final_helper_seventeen_fit_probability nodes (word packet)).trans (mul_le_mul' (by exact_mod_cast long) le_rfl))

open scoped Classical in
open OracleProgram (Program runPrefix) in
/-- A prefix-fixed word may vary from read to read. A successful table with
at most sixteen agreeing columns consumes the per-byte budget at 11 bytes. -/
private theorem final_helper_fit_le_logged_bytes {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (nodes : Fin 32 ↪ BabyBear)
    (word : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Fin 32 → Row → Fin b → BabyBear) :
    ∀ (cap factor : ℕ), (∀ packet key,
      Pr{let draw ← $ᵗ NativeFinalColumnOverlap.Draw}[∃ t, (finalHelperAgreements nodes (word packet key) t).card ≤ cap ∧
        ∀ j, draw j ∈ finalHelperAgreements nodes (word packet key) t] ≤ factor * (1 / (2 : ENNReal)^128)) →
    ∀ (floor : ℕ) (rate : ENNReal), factor * (1 / (2 : ENNReal)^128) ≤ floor * rate →
    let agrees := fun packet key => finalHelperAgreements nodes (word packet key)
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      floor ≤ key.length ∧ ∃ t, (agrees packet key t).card ≤ cap ∧
        ∀ j, NativeFinalColumnOverlapLifetime.nativeDraw key world j ∈ agrees packet key t} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * rate ∂law := by
  intro cap factor probability floor rate price agrees
  apply packet_test_le_logged_bytes program (fun packet key draw => floor ≤ key.length ∧
    ∃ t, (agrees packet key t).card ≤ cap ∧ ∀ j, draw j ∈ agrees packet key t)
  intro packet key
  by_cases size : floor ≤ key.length
  · simp only [size, true_and]
    apply (probability packet key).trans
    exact price.trans (mul_le_mul' (by exact_mod_cast size) le_rfl)
  · simp [size]

open scoped Classical in
open OracleProgram (Program runPrefix) in
theorem final_helper_sparse_fit_le_logged_bytes {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (nodes : Fin 32 ↪ BabyBear)
    (word : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Fin 32 → Row → Fin b → BabyBear) :
    ∀ (floor : ℕ) (rate : ENNReal), 11 * (1 / (2 : ENNReal)^128) ≤ floor * rate →
    let agrees := fun packet key => finalHelperAgreements nodes (word packet key)
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      floor ≤ key.length ∧ ∃ t, (agrees packet key t).card ≤ 16 ∧
        ∀ j, NativeFinalColumnOverlapLifetime.nativeDraw key world j ∈ agrees packet key t} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * rate ∂law :=
  final_helper_fit_le_logged_bytes program nodes word 16 11 (fun p k => final_helper_sparse_fit_probability nodes (word p k))

open scoped Classical in
open OracleProgram (Program runPrefix) in
theorem final_helper_seventeen_fit_le_logged_bytes {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (nodes : Fin 32 ↪ BabyBear)
    (word : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Fin 32 → Row → Fin b → BabyBear) :
    ∀ (floor : ℕ) (rate : ENNReal), 9391 * (1 / (2 : ENNReal)^128) ≤ floor * rate →
    let agrees := fun packet key => finalHelperAgreements nodes (word packet key)
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      floor ≤ key.length ∧ ∃ t, (agrees packet key t).card ≤ 17 ∧
        ∀ j, NativeFinalColumnOverlapLifetime.nativeDraw key world j ∈ agrees packet key t} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * rate ∂law :=
  final_helper_fit_le_logged_bytes program nodes word 17 9391 (fun p k => final_helper_seventeen_fit_probability nodes (word p k))

open NativeFinalColumnOverlap (domain count Draw) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open OracleProgram (Program runPrefix) in
/-- Bound the existence of a logged successful native request whose returned draws fit
a sparse table for the word fixed at first exposure of the key. -/
theorem returned_seventeen_fit_le_logged_bytes {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (nodes : Fin 32 ↪ BabyBear)
    (word : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Fin 32 → Row → Fin b → BabyBear) :
    law {world | ∃ (parent : Transcript) (sample : NativeIndexRequest.Result) (draw : Draw),
      let key := NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label domain count
      let request := NativeIndexRequest.request parent NativeGoldPcsColumns.label domain count
      (run request world).run.1 = some sample ∧
      (run request world).run.2.Sublist (run program world).run.2 ∧
      NativeGoldPcsDraws.typed 5 128 sample.draws = some draw ∧ 9391 ≤ key.length ∧
      ∀ first : ProgramFirstStreamRead.First program world key,
        let agrees := finalHelperAgreements nodes (word (runPrefix first.position program world).run key)
        ∃ t, (agrees t).card ≤ 17 ∧ ∀ j, draw j ∈ agrees t} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  apply (measure_mono ?_).trans (final_helper_seventeen_fit_le_logged_bytes program nodes word 9391 _ le_rfl)
  rintro world ⟨parent, sample, draw, returned, visible, decoded, long, fits⟩
  let key := NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label domain count
  let bytes := List.ofFn (InputIndexedOracle.block world key 0 (128 * 8))
  have positive : bytes ≠ [] := by
    intro empty
    have size : bytes.length = 1024 := List.length_ofFn
    simp [empty] at size
  have observed : NativeTranscript.Observation.output key 0 bytes ∈ (run program world).run.2 := by
    apply visible.subset
    rw [NativePrequeryIndexLaw.request_run world _ _ _ _ (by decide +kernel)]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world key 0 bytes positive observed
  have actual := NativeFinalColumnOverlapLifetime.nativeDraw_value parent NativeGoldPcsColumns.label world
  unfold NativeIndexFirstReadLaw.values at actual
  rw [returned, Option.bind_some] at actual
  have same : draw = nativeDraw key world := Option.some.inj (decoded.symm.trans actual)
  obtain ⟨t, small, hit⟩ := fits first
  exact ⟨first.position, key, first.selected, long, t, small, same ▸ hit⟩

open scoped Classical in
open OracleProgram (Program runPrefix) in
theorem final_helper_length_dependent_fit_le_logged_bytes {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (nodes : Fin 32 ↪ BabyBear)
    (word : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Fin 32 → Row → Fin b → BabyBear) :
    ∀ (floor long : ℕ) (rate : ENNReal), 11 * (1 / (2 : ENNReal)^128) ≤ floor * rate →
      9391 * (1 / (2 : ENNReal)^128) ≤ long * rate →
    let agrees := fun packet key => finalHelperAgreements nodes (word packet key)
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      floor ≤ key.length ∧ ∃ t, (agrees packet key t).card ≤ (if long ≤ key.length then 17 else 16) ∧
        ∀ j, NativeFinalColumnOverlapLifetime.nativeDraw key world j ∈ agrees packet key t} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * rate ∂law := by
  intro floor long rate shortPrice longPrice agrees
  apply packet_test_le_logged_bytes program (fun packet key draw => floor ≤ key.length ∧
    ∃ t, (agrees packet key t).card ≤ (if long ≤ key.length then 17 else 16) ∧ ∀ j, draw j ∈ agrees packet key t)
  intro packet key
  by_cases size : floor ≤ key.length
  · simp only [size, true_and]
    by_cases large : long ≤ key.length
    · simp only [ite_eq_left large]
      exact (final_helper_seventeen_fit_probability nodes (word packet key)).trans
        (longPrice.trans (mul_le_mul' (by exact_mod_cast large) le_rfl))
    · simp only [ite_eq_right large]
      exact (final_helper_sparse_fit_probability nodes (word packet key)).trans
        (shortPrice.trans (mul_le_mul' (by exact_mod_cast size) le_rfl))
  · simp [size]

open OracleProgram (Program runPrefix) in
/-- The prefix may select a finite list of agreement sets. Charge their
exact confinement probabilities to this key before seeing the native draw. -/
theorem final_helper_candidate_sets_le_logged_bytes {A : Type} (program : Program A)
    (sets : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Finset (Finset (Fin 32))) :
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      (∑ s ∈ sets packet key, s.card ^ 128) ≤ key.length * 16^128 ∧
      ∃ s ∈ sets packet key, ∀ j, NativeFinalColumnOverlapLifetime.nativeDraw key world j ∈ s} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  classical
  apply packet_test_le_logged_bytes program (fun packet key draw =>
    (∑ s ∈ sets packet key, s.card ^ 128) ≤ key.length * 16^128 ∧ ∃ s ∈ sets packet key, ∀ j, draw j ∈ s)
  intro packet key
  by_cases budget : (∑ s ∈ sets packet key, s.card ^ 128) ≤ key.length * 16^128
  · simp only [budget, true_and]
    apply (prEvent_exists_finset_le _ _ (fun s (draw : Fin 128 → Fin 32) => ∀ j, draw j ∈ s)).trans
    simp only [ColumnOpening.probability_all_draws_in, Fintype.card_fin]
    have num : (∑ s ∈ sets packet key, ((s.card : NNReal)/32)^128) ≤
        (key.length : NNReal) * (1/2^128) := by
      simp only [div_pow, ← Finset.sum_div]
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (∑ s ∈ sets packet key, (s.card : NNReal)^128) ≤ (key.length : NNReal) * 16^128 := by
        exact_mod_cast budget
      apply (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
      rw [mul_assoc, ← mul_pow]
      norm_num
    simpa only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast,
      ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0), ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0),
      ENNReal.coe_one, ENNReal.coe_ofNat, Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr num
  · simp only [budget, false_and, prEvent_false, zero_le]

open OracleProgram (Program runPrefix) in
/-- A specified matching set of seventeen columns costs at most one
128-bit work unit per logged byte from a key length of 2345 bytes. -/
theorem final_helper_fixed_seventeen_le_logged_bytes {A : Type} (program : Program A)
    (matching : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Finset (Fin 32)) :
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      2345 ≤ key.length ∧ (matching packet key).card ≤ 17 ∧
      ∀ j, NativeFinalColumnOverlapLifetime.nativeDraw key world j ∈ matching packet key} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  apply (measure_mono ?_).trans (final_helper_candidate_sets_le_logged_bytes program (fun packet key => {matching packet key}))
  rintro world ⟨position, key, read, long, small, hit⟩
  refine ⟨position, key, read, ?_, _, Finset.mem_singleton_self _, hit⟩
  rw [Finset.sum_singleton]
  exact (Nat.pow_le_pow_left small 128).trans ((show 17^128 ≤ 2345 * 16^128 by decide).trans
    (Nat.mul_le_mul_right _ long))

open scoped Classical in
/-- A final-helper source table fits at least 22 complete columns. -/
def finalHelperClose {Row : Type} [Fintype Row] {b : ℕ} (nodes : Fin 32 ↪ BabyBear)
    (word : Fin 32 → Row → Fin b → BabyBear) (x : Row → Fin 8 → Fin b → BabyBear) : Prop :=
  22 ≤ (Finset.univ.filter (fun p => ∀ r, BlockEncoder.encode nodes (x r) p = word p r)).card

open scoped Classical in
/-- Two tables each fitting 22 complete columns of one word coincide. -/
theorem finalHelperClose_unique {Row : Type} [Fintype Row] {b : ℕ} (nodes : Fin 32 ↪ BabyBear)
    (word : Fin 32 → Row → Fin b → BabyBear) {x y : Row → Fin 8 → Fin b → BabyBear}
    (hx : finalHelperClose nodes word x) (hy : finalHelperClose nodes word y) : x = y := by
  classical
  by_contra diff
  let agrees := fun (t : Row → Fin 8 → Fin b → BabyBear) => Finset.univ.filter fun p =>
    ∀ r, BlockEncoder.encode nodes (t r) p = word p r
  have fits t p (hp : p ∈ agrees t) := (Finset.mem_filter.mp hp).2
  have bound := ResponseCoefficients.agreement_card_lt_of_distinct nodes Finset.univ (agrees x) (agrees y)
    word x y diff (Finset.subset_univ _) (Finset.subset_univ _) (fits _) (fits _)
  simp only [Finset.card_univ, Fintype.card_fin] at bound
  change 22 ≤ (agrees x).card at hx
  change 22 ≤ (agrees y).card at hy
  omega

open OracleProgram (Program runPrefix) in
/-- When a prefix-selected word has a close table, every sampled fit to a
different table is charged at this read, with no previous-draw requirement. -/
theorem final_helper_nonclose_fit_le_logged_bytes {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (nodes : Fin 32 ↪ BabyBear)
    (raw : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Fin 32 → Row → Fin b → BabyBear) :
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      4096 ≤ key.length ∧ ∃ x y : Row → Fin 8 → Fin b → BabyBear,
        finalHelperClose nodes (raw packet key) x ∧ y ≠ x ∧
        ∀ j r, BlockEncoder.encode nodes (y r) (NativeFinalColumnOverlapLifetime.nativeDraw key world j) =
          raw packet key (NativeFinalColumnOverlapLifetime.nativeDraw key world j) r} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  classical
  apply packet_test_le_logged_bytes program (fun packet key draw => 4096 ≤ key.length ∧
    ∃ x y : Row → Fin 8 → Fin b → BabyBear, finalHelperClose nodes (raw packet key) x ∧ y ≠ x ∧
      ∀ j r, BlockEncoder.encode nodes (y r) (draw j) = raw packet key (draw j) r)
  intro packet key
  by_cases size : 4096 ≤ key.length
  · simp only [size, true_and]
    by_cases existsClose : ∃ x, finalHelperClose nodes (raw packet key) x
    · obtain ⟨ref, near⟩ := existsClose
      apply (prEvent_mono _ _ _ ?_).trans ((NativeBrakedownCalibration.final_helper_22_alternative_probability
        nodes (raw packet key) ref near).trans ?_)
      · rintro draw ⟨x, y, close, diff, hit⟩
        exact ⟨y, finalHelperClose_unique nodes _ close near ▸ diff, hit⟩
      · calc
          _ = (4096 : ENNReal) * (1 / (2 : ENNReal)^128) := by
            have h : 1 / (2 : NNReal)^116 = 4096 * (1 / (2 : NNReal)^128) := by norm_num
            simpa only [ENNReal.coe_mul, ENNReal.coe_div (by positivity : (2 : NNReal)^116 ≠ 0),
              ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0), ENNReal.coe_one,
              ENNReal.coe_pow, ENNReal.coe_ofNat] using congrArg (fun n : NNReal => (n : ENNReal)) h
          _ ≤ _ := mul_le_mul' (by exact_mod_cast size) le_rfl
    · rw [prEvent_congr _ _ (fun _ => False) (fun _ => iff_false_intro (by
        rintro ⟨x, _, close, _⟩
        exact existsClose ⟨x, close⟩)), prEvent_false]
      exact zero_le
  · simp [size]

open scoped Classical in
open OracleProgram (Program runPrefix) in
/-- Eight sampled columns determine the first table. Its full agreement
count can certify the later read even when the earlier draw has small support. -/
theorem final_helper_close_pair_le_logged_bytes {A Row : Type} [Fintype Row] {b : ℕ}
    (program : Program A) (nodes : Fin 32 ↪ BabyBear)
    (first : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → NativeFinalColumnOverlap.Draw)
    (raw : ((Program A ⊕ A) × List NativeTranscript.Observation) → Input → Fin 32 → Row → Fin b → BabyBear) :
    let close := fun packet key (x : Row → Fin 8 → Fin b → BabyBear) =>
      finalHelperClose nodes (raw packet key) x
    law {world | ∃ position key,
      let packet := (runPrefix position program world).run
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
      4096 ≤ key.length ∧ 8 ≤ (Finset.univ.image (first packet key)).card ∧
      ∃ x y : Row → Fin 8 → Fin b → BabyBear, close packet key x ∧ y ≠ x ∧
        (∀ j r, BlockEncoder.encode nodes (x r) (first packet key j) = raw packet key (first packet key j) r) ∧
        ∀ j r, BlockEncoder.encode nodes (y r) (NativeFinalColumnOverlapLifetime.nativeDraw key world j) =
          raw packet key (NativeFinalColumnOverlapLifetime.nativeDraw key world j) r} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro close
  apply (measure_mono ?_).trans (final_helper_nonclose_fit_le_logged_bytes program nodes raw)
  rintro world ⟨position, key, read, size, _, x, y, near, diff, _, fit⟩
  exact ⟨position, key, read, size, x, y, near, diff, fit⟩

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
