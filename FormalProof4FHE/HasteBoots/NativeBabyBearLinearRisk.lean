module

public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupLogBudget
public import FormalProof4FHE.HasteBoots.DecompositionLinear
public import FormalProof4FHE.HasteBoots.NativeBabyBearColumnAuthentication
public import FormalProof4FHE.HasteBoots.NativeFieldVectorLaw
public import FormalProof4FHE.HasteBoots.NativeMerkleShapeFamily
public import FormalProof4FHE.HasteBoots.NativePackedInterpolation
public import FormalProof4FHE.HasteBoots.ParentFactorFiber
public import FormalProof4FHE.HasteBoots.OracleFiberOuterBound
public import FormalProof4FHE.HasteBoots.FactorPosteriorMismatch
public import FormalProof4FHE.HasteBoots.PackedLinearFirstZero
public import FormalProof4FHE.HasteBoots.QuotedReceiptCoverage

public import FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace

public import FormalProof4FHE.HasteBoots.NativeGoldPbsDigits

public import FormalProof4FHE.HasteBoots.NativeBabyBearLinearMessage

import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearLinearRisk

open NativeFields (BabyBear babyBearModulus)
open NativeTranscript (FieldPhase)
open InputIndexedOracle (World law)
open OracleProgram (Program run)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory

noncomputable section

local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

open NativeBrakedownCalibration (Role left roleVariables) in
open NativeBabyBearLookupTerminal (sourceReferenceTable sourceReferenceLog) in
/-- The ordered packed linear source family obtained from the same root
snapshots and low-lane addresses as the BabyBear lookup reader. -/
noncomputable def linearReferenceSources {A Factor : Type} (program : Program A) (world : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source) :
    Factor → MatrixFold.Cube (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) →
      Fin 8 → BabyBear :=
  fun factor cell lane =>
    sourceReferenceTable role isSource dummy (roots factor).2 (sourceReferenceLog program world dummy)
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell))

open NativeBrakedownCalibration (left roleVariables) in
open NativeBabyBearLookupTerminal (finalSourceDescriptor finalSourceReferenceTable_eq_registeredOwner_of_inputCap) in
/-- Every factor of the ambient source family agrees with its registered
owner under the common final-source decoder. -/
theorem finalReferenceSources_eq_registeredOwners {A Factor : Type} (program : Program A) (world : World)
    (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source)
    (logs : Factor → MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (bounded : ∀ entry ∈ (NativeRootFamilyHistory.reconstruct
      NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2.hash.log,
      entry.1.length ≤ 2 ^ 256)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (recorded : ∀ factor,
      ⟨((roots factor).1, ⟨(ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height, by decide +kernel⟩),
        ⟨(roots factor).2, logs factor⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.checkpoints.checkpoints) :
    linearReferenceSources program world .finalSource (Or.inr rfl) dummy roots =
      (fun factor => RecordedPaddedSource.logical (finalSourceDescriptor (roots factor).1)
        NativeBabyBearColumnAuthentication.fieldEncoding dummy
        (left .babyBear .finalSource + (roleVariables .babyBear .finalSource - left .babyBear .finalSource))
        ⟨(roots factor).2, logs factor⟩) := by
  funext factor cell lane
  exact finalSourceReferenceTable_eq_registeredOwner_of_inputCap program world dummy (roots factor).1 (roots factor).2
    (logs factor) (fun entry present => bounded entry
      (NativeRootFamilyHistory.checkpoint_log_included NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2 _ _ (recorded factor) entry present))
    safe (recorded factor) cell lane

open NativeBrakedownCalibration (left roleVariables) in
open NativeBabyBearLookupTerminal (finalSourceDescriptor) in
/-- Independently retained checkpoints for the same final-source roots
give identical logical tables in a safe final history. -/
theorem finalRegisteredOwners_agree {A Factor : Type} (program : Program A) (world : World)
    (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source)
    (first second : Factor → MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (bounded : ∀ entry ∈ (NativeRootFamilyHistory.reconstruct
      NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2.hash.log,
      entry.1.length ≤ 2 ^ 256)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    let registered := fun (logs : Factor → MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest) =>
      ∀ factor,
      ⟨((roots factor).1, ⟨(ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height, by decide +kernel⟩),
        ⟨(roots factor).2, logs factor⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.checkpoints.checkpoints
    registered first → registered second →
    let decode := fun (logs : Factor → MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
      factor => RecordedPaddedSource.logical (finalSourceDescriptor (roots factor).1)
        NativeBabyBearColumnAuthentication.fieldEncoding dummy
        (left .babyBear .finalSource + (roleVariables .babyBear .finalSource - left .babyBear .finalSource))
        ⟨(roots factor).2, logs factor⟩
    decode first = decode second := by
  intro registered firstRecorded secondRecorded
  exact
    (finalReferenceSources_eq_registeredOwners program world dummy roots first bounded safe
      firstRecorded).symm.trans
      (finalReferenceSources_eq_registeredOwners program world dummy roots second bounded safe
      secondRecorded)

open NativeBrakedownCalibration (left roleVariables) in
open NativeBabyBearLookupTerminal (finalSourceDescriptor sourceReferenceLog finalSourceReferenceTable_eq_readOwner) in
/-- One observed positive sampler read quoting an ordered source family
supplies registered checkpoint logs and the corresponding logical tables. -/
theorem finalReferenceSources_of_read {A Factor : Type} (program : Program A) (world : World)
    (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source)
    (input bytes : InputIndexedOracle.Input) (offset : ℕ) (positive : bytes ≠ [])
    (observed : NativeTranscript.Observation.output input offset bytes ∈ (run program world).run.2)
    (mentioned : ∀ factor, roots factor ∈ NativeParentLedger.direct input)
    (bounded : ∀ entry ∈ sourceReferenceLog program world dummy, entry.1.length < 2 ^ 64)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    ∃ logs : Factor → MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest,
      (∀ factor,
        ⟨((roots factor).1, ⟨(ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height, by decide +kernel⟩),
          ⟨(roots factor).2, logs factor⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program world).run.2).2.checkpoints.checkpoints) ∧
      linearReferenceSources program world .finalSource (Or.inr rfl) dummy roots =
        (fun factor => RecordedPaddedSource.logical (finalSourceDescriptor (roots factor).1)
          NativeBabyBearColumnAuthentication.fieldEncoding dummy
          (left .babyBear .finalSource + (roleVariables .babyBear .finalSource - left .babyBear .finalSource))
          ⟨(roots factor).2, logs factor⟩) := by
  have snapshot factor := finalSourceReferenceTable_eq_readOwner program world dummy (roots factor)
    input bytes offset positive observed (mentioned factor) bounded safe
  choose logs registered decoded using snapshot
  exact ⟨logs, registered, funext (fun factor => funext (fun cell => funext (decoded factor cell)))⟩

open NativeBabyBearColumnChecks (RawQuery QueryPair queryPairValue interpretPair) in
open NativeBabyBearLookupProjection (rawMatrix interpret_rawMatrix) in
open NativeFieldRepresentation (babyOfValue) in
/-- Encode the sampled width-eight pairs in native row-major matrix order. -/
def linearRawQuery {n : ℕ} (query : PackedSumcheckSubclaim.Query BabyBear 8 n) (fits : n < 2 ^ 64) : RawQuery :=
  ⟨query.toList.map (fun pair =>
    (rawMatrix 8 (by decide) (pair false), rawMatrix 8 (by decide) (pair true))),
    by simpa only [List.length_map, PackedSumcheckSubclaim.Query.length_toList] using fits⟩

open NativeBabyBearColumnChecks (QueryPair queryPairValue interpretPair) in
open NativeBabyBearLookupProjection (rawMatrix interpret_rawMatrix) in
open NativeFieldRepresentation (babyOfValue babyValue_ofValue) in
/-- The single-opening decoder recovers exactly the linear sampler's
ordered pairs, including both matrices of each pair. -/
theorem linearRawQuery_matrices {n : ℕ} (query : PackedSumcheckSubclaim.Query BabyBear 8 n)
    (fits : n < 2 ^ 64) (native : List (QueryPair 8))
    (decoded : (linearRawQuery query fits).val.mapM (interpretPair 8) = some native) :
    native.map queryPairValue = query.toList := by
  let wire := fun (pair : MatrixFold.Pair (F := BabyBear) (Lane := Fin 8)) =>
    (rawMatrix 8 (by decide) (pair false), rawMatrix 8 (by decide) (pair true))
  let parsed := fun (pair : MatrixFold.Pair (F := BabyBear) (Lane := Fin 8)) =>
    fun bit (index : Fin (8 * 8)) =>
      babyOfValue (pair bit (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2)
  have pairDecoded (pair : MatrixFold.Pair (F := BabyBear) (Lane := Fin 8)) :
      interpretPair 8 (wire pair) = some (parsed pair) := by
    simp only [wire, interpretPair, interpret_rawMatrix, Option.bind_eq_bind, Option.bind_some]
    congr 1
    funext bit index
    cases bit <;> rfl
  have allDecoded (pairs : List (MatrixFold.Pair (F := BabyBear) (Lane := Fin 8))) :
      (pairs.map wire).mapM (interpretPair 8) = some (pairs.map parsed) := by
    induction pairs with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.map_cons, List.mapM_cons, pairDecoded, ih]
      rfl
  have parsedAt := allDecoded query.toList
  change (query.toList.map wire).mapM (interpretPair 8) = some native at decoded
  have nativeEq : native = query.toList.map parsed := Option.some.inj (decoded.symm.trans parsedAt)
  rw [nativeEq, List.map_map]
  have pairValue (pair : MatrixFold.Pair (F := BabyBear) (Lane := Fin 8)) :
      queryPairValue (parsed pair) = pair := by
    funext bit row column
    simp only [parsed, queryPairValue, Equiv.symm_apply_apply, babyValue_ofValue]
  exact List.map_congr_left (fun pair _ => pairValue pair) |>.trans (List.map_id _)

open NativeFieldRepresentation (babyOfValue) in
/-- Encode the eight advertised lanes checked by the linear verifier. -/
def linearRawClaim (values : Fin 8 → BabyBear) : NativeBabyBearColumnAuthentication.Row :=
  ⟨List.ofFn (fun lane => babyOfValue (values lane)), by simp⟩

theorem linearRawClaim_values (values : Fin 8 → BabyBear) :
    (linearRawClaim values).val.map NativeFieldRepresentation.babyValue = List.ofFn values := by
  simp [linearRawClaim, NativeFieldRepresentation.babyValue_ofValue]

open NativeBrakedownCalibration (Role left roleVariables message radius) in
open NativeBabyBearLookupTerminal (sourceReferenceTable sourceReferenceLog splitCodedWord) in
/-- The packed linear table is the original Brakedown decoded table in its
native lane order, with exactly the same root and snapshot as the lookup. -/
theorem linearReferenceSources_eq_decoded {A Factor : Type} (program : Program A) (world : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source)
    (factor : Factor) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let front := left .babyBear role
    let suffix := roleVariables .babyBear role - front
    let blocks := message .babyBear role
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
    let word := NativeBabyBearColumnChecks.snapshotWord g dummy (roots factor).2 (sourceReferenceLog program world dummy)
    let source := CommonSource.decode
      (BlockCode.code domain blocks g.blockWidth : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear))
      (radius .babyBear role) word
    linearReferenceSources program world role isSource dummy roots factor =
      SubclaimSourceLayout.source (NativeBabyBearColumnChecks.extractSourceTable domain
        (show 2 ^ suffix ≤ blocks * g.blockWidth by rcases isSource with rfl | rfl <;> decide +kernel)
        (splitCodedWord (show 2 ^ front * 8 = g.rows by rcases isSource with rfl | rfl <;> decide +kernel) source)) := by
  dsimp only
  funext cell lane
  unfold linearReferenceSources sourceReferenceTable NativeBabyBearLookupTerminal.decodedSourceTable
    LookupSourceFlattening.flatten
  rw [Equiv.apply_symm_apply]
  have laneEq : (ExtensionQuery.nativeLanes (show 6 + 2 = 2 ^ 3 by decide)).symm
      ((FlatMatrixFold.index 3).symm lane) = lane := by
    simp [ExtensionQuery.nativeLanes]
  rw [laneEq]

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables message radius) in
open NativeBabyBearLookupTerminal (sourceReferenceLog sourceWordNear accepted_nearby_packed_linear_bound) in
open NativeBabyBearColumnChecks (QueryPair queryPairValue structuredWeights) in
open NativeUsizeMessage (Usize) in
/-- Specialize the nearby opening bound to a wrong claim against one of
the same committed sources used by the BabyBear linear relation. -/
theorem linearReferenceOpening_nearby_bound {A Factor : Type} (program : Program A) (world : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source) (factor : Factor)
    (query : PackedSumcheckSubclaim.Query BabyBear 8
      (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)))
    (native : List (QueryPair 8)) (same : native.map queryPairValue = query.toList)
    (claim : NativeBabyBearColumnAuthentication.Row) (raw : NativeBabyBearSingleOpening.Responses)
    (random : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count indexDomain : Usize) (columns : List NativeBabyBearColumnAuthentication.Column) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let front := left .babyBear role
    let blocks := message .babyBear role
    let root := (roots factor).2
    let log := sourceReferenceLog program world dummy
    let opening := NativeBabyBearSingleOpening.verifyResponses g 8 blocks front
      native claim raw random parent count indexDomain root columns
    (run opening world).run.1 = true →
    sourceWordNear role dummy root log →
    List.ofFn (query.fold (linearReferenceSources program world role isSource dummy roots factor)) ≠
      claim.val.map NativeFieldRepresentation.babyValue →
    ∃ responses draw,
      NativeBabyBearColumnChecks.prepareResponses g.height g.columns blocks g.blockWidth 8
        random raw.1.val [(structuredWeights (native.take front), raw.2.val)] = some responses ∧
      NativeIndexFirstReadLaw.values g.height (NativeBabyBearSingleOpening.bindResponses parent raw)
        NativeGoldPcsColumns.label indexDomain count world = some draw ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g 8 responses root draw columns) world).run.1 = true ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g 8 responses root draw columns) world).run.2.Sublist
        (run opening world).run.2 ∧
      (NativeBabyBearColumnChecks.matchingPositions g 8 responses dummy root log).card ≤
        radius .babyBear role + (blocks - 1) := by
  intro g front blocks root log opening accepted near wrong
  let suffix := roleVariables .babyBear role - front
  let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role
  let _ : NeZero blocks := ⟨by rcases isSource with rfl | rfl <;> decide +kernel⟩
  have stride : g.stride = 2 ^ g.height * g.blockWidth := by rcases isSource with rfl | rfl <;> decide +kernel
  have rows : 2 ^ front * 8 = g.rows := by rcases isSource with rfl | rfl <;> decide +kernel
  have cols : g.columns = 2 ^ suffix := by rcases isSource with rfl | rfl <;> decide +kernel
  have capacity : 2 ^ suffix ≤ blocks * g.blockWidth := by rcases isSource with rfl | rfl <;> decide +kernel
  apply accepted_nearby_packed_linear_bound g blocks stride rows cols native query same claim raw random
    parent count indexDomain dummy root columns world log accepted
    (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role) capacity (radius .babyBear role) near
  rw [linearReferenceSources_eq_decoded program world role isSource dummy roots factor] at wrong
  exact wrong

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables message) in
open NativeBabyBearLookupTerminal (HelperOpeningFailure accepted_packed_linear_failure) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearSingleOpening (verifyFromParameters) in
/-- The false lane vector from the linear relation enters the single-opening
events at the original sampled query of its committed factor. -/
theorem linearReferenceOpening_failure {A Factor : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (fuel : ℕ) (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source) (factor : Factor)
    (query : PackedSumcheckSubclaim.Query BabyBear 8
      (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)))
    (values : Fin 8 → BabyBear) (raw : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (columns : List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 8)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (framed : NativeTranscriptFraming.Framed parent)
    (lengthFits : left .babyBear role + (roleVariables .babyBear role - left .babyBear role) < 2 ^ 64) :
    let native := linearRawQuery query lengthFits
    let claim := linearRawClaim values
    let root := (roots factor).2
    let opening := verifyFromParameters parameters fuel native claim raw parent root columns
    (NativeBabyBearSingleOpening.queryBytes root native claim).length < TranscriptFrame.lengthLimit →
    (NativeBabyBearSingleOpening.responsesCodec.encode raw).length < TranscriptFrame.lengthLimit →
    (run opening world).run.1 = true →
    (run opening world).run.2.Sublist (run program world).run.2 →
    CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    values ≠ query.fold (linearReferenceSources program world role isSource dummy roots factor) →
    HelperOpeningFailure program world parent.profile dummy := by
  intro native claim root opening queryFits responseFits accepted included safe wrong
  obtain ⟨before, encoded, valid⟩ := framed
  apply accepted_packed_linear_failure program world parameters role isSource fuel native claim query
    (linearRawQuery_matrices query lengthFits) raw parent dummy root columns built widthEq leftEq blocksEq power quota
    before encoded valid queryFits responseFits accepted included safe
  change List.ofFn (query.fold (linearReferenceSources program world role isSource dummy roots factor)) ≠
    (linearRawClaim values).val.map NativeFieldRepresentation.babyValue
  rw [linearRawClaim_values]
  exact fun same => wrong (List.ofFn_injective same.symm)

open NativeBabyBearSingleOpening (HelperOpening) in
/-- The linear opening loop uses the ordered original roots and advertised
lane vectors. Its transcript flow is the shared single-opening loop. -/
def linearOpeningItems {n : ℕ} (roots : Fin n → NativeCanonicalLookupWire.Source)
    (values : Fin n → Fin 8 → BabyBear)
    (responses : Fin n → NativeBabyBearSingleOpening.Responses)
    (columns : Fin n → List NativeBabyBearColumnAuthentication.Column) : List HelperOpening :=
  List.ofFn fun i => ⟨(roots i).2, linearRawClaim (values i), responses i, columns i⟩

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables message) in
open NativeBabyBearLookupTerminal (HelperOpeningFailure) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearSingleOpening (verifyHelperLoop queryBytes responsesCodec) in
/-- An accepted ordered linear opening loop exposes the actual framed
opening call for the incorrect factor and routes that call to the priced
single-opening events. -/
theorem linearOpeningLoop_failure {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (fuel : ℕ) (dummy : NativeRootMessage.Digest) {n : ℕ}
    (roots : Fin n → NativeCanonicalLookupWire.Source) (factor : Fin n)
    (query : PackedSumcheckSubclaim.Query BabyBear 8
      (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)))
    (values : Fin n → Fin 8 → BabyBear)
    (responses : Fin n → NativeBabyBearSingleOpening.Responses)
    (columns : Fin n → List NativeBabyBearColumnAuthentication.Column)
    (parent returned : Transcript)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 8)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (framed : NativeTranscriptFraming.Framed parent)
    (lengthFits : left .babyBear role + (roleVariables .babyBear role - left .babyBear role) < 2 ^ 64) :
    let native := linearRawQuery query lengthFits
    let items := linearOpeningItems roots values responses columns
    let opening := verifyHelperLoop parameters fuel native items parent
    (∀ i, (queryBytes (roots i).2 native (linearRawClaim (values i))).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode (responses i)).length < TranscriptFrame.lengthLimit) →
    (run opening world).run.1 = some returned →
    (run opening world).run.2.Sublist (run program world).run.2 →
    CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    values factor ≠ query.fold (linearReferenceSources program world role isSource dummy roots factor) →
    HelperOpeningFailure program world parent.profile dummy := by
  intro native items opening fits accepted included safe wrong
  have itemFits : ∀ item ∈ items, (queryBytes item.root native item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit := by
    intro item member
    change item ∈ List.ofFn _ at member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact fits i
  have length : items.length = n := List.length_ofFn
  let ordinal : Fin items.length := Fin.cast length.symm factor
  obtain ⟨before, after, extension, beforeFramed, _, verified, observed⟩ :=
    NativeBabyBearSingleOpening.verifyHelperLoop_call parameters fuel native items parent world returned
      framed itemFits accepted ordinal
  have item : items.get ordinal = ⟨(roots factor).2, linearRawClaim (values factor), responses factor, columns factor⟩ := by
    change (List.ofFn _)[ordinal.val] = _
    rw [List.getElem_ofFn]
    rfl
  rw [item] at verified observed
  obtain ⟨_, _, _, profile⟩ := extension
  rw [← profile]
  exact linearReferenceOpening_failure program world parameters role isSource fuel dummy roots factor query
    (values factor) (responses factor) before (columns factor) built widthEq leftEq blocksEq power quota beforeFramed lengthFits
    (fits factor).1 (fits factor).2 verified (observed.trans included) safe wrong

open InputIndexedOracle (Input) in
open NativeBrakedownCalibration (Role) in
open NativeBabyBearLookupTerminal (sourceReferenceTable_eq_of_snapshot sourceReferenceLog) in
/-- Once every ordered source root has its checkpoint at the selected read,
root safety and history agreement fix the entire linear residual's source family. -/
theorem linearReferenceSources_on_fiber {A Factor : Type} (program : Program A) (world other : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source)
    (input : Input) (first : ProgramFirstStreamRead.First program world input)
    (otherFirst : ProgramFirstStreamRead.First program other input)
    (position : otherFirst.position = first.position)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) world).run)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (otherSafe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2)
    (fixed : ∀ factor, ∃ (checkpoint : MerkleTreeExtractor.QueryLog Input NativeRootMessage.Digest)
      (heightFits : (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height < 64),
      ∀ offset bytes, bytes ≠ [] → ∀ after,
        ⟨((roots factor).1, ⟨(ClosedByteMachineBabyBearFieldWork.roleGeometry role).height, heightFits⟩),
          ⟨(roots factor).2, checkpoint⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          ((OracleProgram.runPrefix first.position program world).run.2 ++ .output input offset bytes :: after)).2.checkpoints.checkpoints) :
    linearReferenceSources program world role isSource dummy roots =
      linearReferenceSources program other role isSource dummy roots := by
  funext factor cell lane
  obtain ⟨checkpoint, heightFits, atRead⟩ := fixed factor
  have word := NativeBabyBearLookupRegistry.referenceWord_on_scalar_fiber program world other dummy
    (roots factor) input first otherFirst position
    (ParentFactorFiber.receipt_packet (OracleProgram.prefix_replay first.position program) world other fiber)
    _ heightFits checkpoint atRead otherSafe
  have original := NativeBabyBearLookupRegistry.referenceWord_on_scalar_fiber program world world dummy
    (roots factor) input first first rfl rfl _ heightFits checkpoint atRead safe
  unfold linearReferenceSources
  rw [sourceReferenceTable_eq_of_snapshot role isSource dummy (roots factor).2
    (sourceReferenceLog program world dummy) (sourceReferenceLog program other dummy) (original.symm.trans word)]

open InputIndexedOracle (Input) in
open NativeBrakedownCalibration (Role) in
/-- Directly quoted source roots supply the first-read checkpoints needed
for the packed linear source family. -/
theorem linearReferenceSources_on_quoted_fiber {A Factor : Type} (program : Program A) (world other : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (dummy : NativeRootMessage.Digest) (roots : Factor → NativeCanonicalLookupWire.Source)
    (input : Input) (first : ProgramFirstStreamRead.First program world input)
    (otherFirst : ProgramFirstStreamRead.First program other input)
    (position : otherFirst.position = first.position)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) world).run)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (otherSafe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2)
    (quoted : ∀ factor, roots factor ∈ NativeParentLedger.direct input) :
    linearReferenceSources program world role isSource dummy roots =
      linearReferenceSources program other role isSource dummy roots := by
  apply linearReferenceSources_on_fiber program world other role isSource dummy roots input first otherFirst position
    fiber safe otherSafe
  intro factor
  obtain ⟨checkpoint, retained⟩ := NativeRootFamilyHistory.checkpoint_at_positive_read
    NativeBabyBearColumnAuthentication.encoding dummy (OracleProgram.runPrefix first.position program world).run.2
    input (roots factor) (quoted factor)
  have heightFits := (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role).trans_lt (by decide : 26 < 64)
  exact ⟨checkpoint, heightFits, fun offset bytes positive after =>
    retained offset bytes positive after ⟨_, heightFits⟩⟩

open NativeTranscript (Transcript) in
/-- Bind the ordered source contexts and trusted relations with the
non-hiding Brakedown linear frame used by the native verifier. -/
def bindLinearParent (parent : Transcript) (binding : NativeBabyBearLinearMessage.Data) : Transcript :=
  NativeTranscript.appendBytes parent NativeBabyBearLinearMessage.label (NativeBabyBearLinearMessage.codec.encode binding)

open NativeTranscript (Transcript) in
/-- Every key following a valid linear binding directly quotes its ordered
source commitments in the root ledger. -/
theorem quoted_sources_of_linear_binding (parent target : Transcript) (binding : NativeBabyBearLinearMessage.Data)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : (NativeBabyBearLinearMessage.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (extension : NativeTranscriptExtension.Extends (bindLinearParent parent binding) target) :
    binding.1.val.Sublist (NativeParentLedger.direct target.input) := by
  obtain ⟨before, beforeBytes, beforeValid⟩ := framed
  obtain ⟨after, afterValid, targetBytes, _⟩ := extension
  let frame : TranscriptFrame.Frame := ⟨1, NativeBabyBearLinearMessage.label, NativeBabyBearLinearMessage.codec.encode binding⟩
  have frameValid : TranscriptFrame.Valid frame := by
    refine ⟨?_, fits⟩
    change NativeBabyBearLinearMessage.label.length < TranscriptFrame.lengthLimit
    decide +kernel
  have bytes : target.input = TranscriptFrame.encodeMany (before ++ frame :: after) := by
    rw [targetBytes]
    change (parent.input ++ TranscriptFrame.encode frame) ++ TranscriptFrame.encodeMany after = _
    rw [beforeBytes, SingleOpeningExposure.encodeMany_append]
    simp only [TranscriptFrame.encodeMany, List.append_assoc]
  have valid : ∀ f ∈ before ++ frame :: after, TranscriptFrame.Valid f := by
    intro f present
    rcases List.mem_append.mp present with prior | later
    · exact beforeValid f prior
    · rcases List.mem_cons.mp later with rfl | rest
      · exact frameValid
      · exact afterValid f rest
  have read : NativeRootInputView.frameSources frame = some binding.1.val := by
    change NativeRootInputView.frameSources
      ⟨1, NativeGoldLinearMessage.label, NativeBabyBearLinearMessage.codec.encode binding⟩ = _
    have registry : NativeGoldLinearMessage.label ≠ NativeCanonicalLookupWire.registryLabel := by decide +kernel
    have lookup : NativeGoldLinearMessage.label ≠ NativeCanonicalLookupWire.label := by decide +kernel
    have batch : NativeGoldLinearMessage.label ≠ NativeTranscript.utf8 "mw batched row-code v1" := by decide +kernel
    simp only [NativeRootInputView.frameSources, ite_true, registry, lookup, batch, ite_false]
    exact NativeBabyBearLinearMessage.ledger_reads binding
  rw [NativeParentLedger.direct, bytes, NativeRootInputView.raw_complete _ valid]
  exact NativeRootInputView.recognized_sources _ frame (List.mem_append_right _ List.mem_cons_self) _ read

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role) in
/-- The native linear binding gives source agreement directly on the
selected key's history fiber under the existing root safety condition. -/
theorem linearReferenceSources_on_bound_fiber {A : Type} (program : Program A) (world other : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (dummy : NativeRootMessage.Digest) (parent target : Transcript) (binding : NativeBabyBearLinearMessage.Data)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : (NativeBabyBearLinearMessage.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (extension : NativeTranscriptExtension.Extends (bindLinearParent parent binding) target)
    (first : ProgramFirstStreamRead.First program world target.input)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) world).run)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (otherSafe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2) :
    linearReferenceSources program world role isSource dummy binding.1.val.get =
      linearReferenceSources program other role isSource dummy binding.1.val.get := by
  have before := ParentFactorFiber.old_packet (OracleProgram.runPrefix first.position program) world other fiber
  apply linearReferenceSources_on_quoted_fiber program world other role isSource dummy binding.1.val.get
    target.input first (ProgramFirstReadFiber.transport first other before) rfl fiber safe otherSafe
  intro factor
  exact (quoted_sources_of_linear_binding parent target binding framed fits extension).subset (List.get_mem _ _)

/-- The three canonical linear checks use one query. If the committed
relation is false, acceptance exposes a wrong opening value or one first
zero fold selected from the committed sources. -/
theorem reconstruction_failure_cases {digits n width : ℕ}
    (radix : BabyBear)
    (sources : Fin (2 * digits + 2) → MatrixFold.Cube n → Fin width → BabyBear)
    (query : PackedSumcheckSubclaim.Query BabyBear width n)
    (values : Fin (2 * digits + 2) → Fin width → BabyBear)
    (checked : PackedLinear.check (DecompositionLinear.relations radix) values = true)
    (wrong : ¬ DecompositionLinear.Relation radix sources) :
    (∃ factor, values factor ≠ query.fold (sources factor)) ∨
      Nonempty (PackedLinearFirstZero.Stop query (DecompositionLinear.relations radix) sources) := by
  classical
  by_cases truthful : ∀ factor, values factor = query.fold (sources factor)
  · exact Or.inr (PackedLinearFirstZero.stopped query _ sources
      (fun holds => wrong ((DecompositionLinear.holds_iff radix sources).mp holds))
      (PackedLinear.truthful_agreement _ sources query values checked truthful))
  · exact Or.inl (not_forall.mp truthful)

/-- A nonzero BabyBear reconstruction residual fixed at the native read
has at most the uniform matrix-fold zero probability, even with retries. -/
theorem conditional_fold_zero {A : Type} (program : Program A) (world : World)
    (dummy : NativeRootMessage.Digest) (position : ℕ) (phase : FieldPhase)
    (fresh : FreshShakeTail.Fresh (NativeShakeKernel.observed
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run.2 world)
      phase.pending.input phase.consumed.length)
    {width remaining : ℕ} (small : 2 * width ≤ babyBearModulus)
    (table : MatrixFold.Cube (remaining + 1) → Fin width → BabyBear) (nonzero : table ≠ 0) :
    let past := ParentFactorFiber.extend (OracleProgram.runPrefix position program)
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (NativeFieldVectorLaw.values babyBearModulus fuel width phase other).elim False
        (fun coefficients => MatrixFold.foldFirst
          (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small) coefficients) table = 0)} ≤
      ((((2 * width - 1 : ℕ) : ENNReal) / Fintype.card BabyBear) ^ width) := by
  intro past
  let checkpoint := { CheckpointExecution.empty NativeMerkleShapeFamily.shape with
    hash := JointHashCache.project (past world).run.2 }
  exact (NativeFieldVectorLaw.eventual_le_uniform
    (ParentFactorFiber.replay (OracleProgram.prefix_replay position program)) world
    NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape checkpoint rfl
    babyBearModulus (by decide) width phase fresh _).trans
      (MatrixCompression.first_zero_bound (NativePackedInterpolation.nodes babyBearModulus small) table nonzero)

open NativeTranscript (Transcript) in
open InputIndexedOracle (Input) in
/-- A completed native coefficient request witnesses the eventual fold event
with exactly the coefficients used by its matrix pair. -/
theorem fold_zero_of_finished_request (width fuel : ℕ) (parent : Transcript)
    (label : Input) (world : World) (state : NativeFieldVector.State) (returned : Transcript)
    (finished : (run (NativeFieldVector.request babyBearModulus fuel parent label width) world).run.1 =
      .finished state returned)
    (small : 2 * width ≤ babyBearModulus) {remaining : ℕ}
    (table : MatrixFold.Cube (remaining + 1) → Fin width → BabyBear)
    (zero : MatrixFold.foldFirst (PackedSumcheckRound.challengePair
      (NativePackedInterpolation.nodes babyBearModulus small)
      (fun index : Fin width => (state.values[index.val]?.getD 0 : BabyBear))) table = 0) :
    ∃ budget,
      (NativeFieldVectorLaw.values babyBearModulus budget width
        (NativeTranscript.beginField parent label babyBearModulus width).run.1 world).elim False
        (fun coefficients => MatrixFold.foldFirst
          (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small) coefficients)
          table = 0) := by
  refine ⟨fuel, ?_⟩
  rw [NativeFieldVectorLaw.finished_values babyBearModulus fuel width parent label world state returned finished]
  exact zero

/-- The native BabyBear source width gives a dyadic upper bound on the
first-zero rate for one fresh matrix challenge. -/
theorem width_eight_fold_rate :
    (((15 : ENNReal) / Fintype.card BabyBear) ^ 8) ≤ 1 / (2 : ENNReal) ^ 216 := by
  rw [NativeFields.babyBear_card]
  have numerical : (((15 : NNReal) / babyBearModulus) ^ 8) ≤ 1 / (2 : NNReal) ^ 216 := by
    apply NNReal.coe_le_coe.mp
    push_cast
    norm_num [NativeFields.babyBearModulus]
  simpa only [ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num [NativeFields.babyBearModulus] : (babyBearModulus : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal) ^ 216 ≠ 0)] using ENNReal.coe_le_coe.mpr numerical


open scoped Classical in
open NativeTranscript (Observation) in
/-- Price the union of reconstruction first-zero events by eligible reads.
The fiber witness supplies one nonzero table before the next draw and
covers every reached failure with that same table. -/
theorem width_eight_first_zeros_le_charge {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (event : ℕ → Set World)
    (eligible : (Program A ⊕ A) × List Observation → Prop)
    (covered : ∀ position world,
      let past := ParentFactorFiber.extend (OracleProgram.runPrefix position program)
      (∃ other, (past other).run = (past world).run ∧ other ∈ event position) →
      eligible (OracleProgram.runPrefix position program world).run ∧
      ∃ (phase : FieldPhase) (remaining : ℕ)
        (table : MatrixFold.Cube (remaining + 1) → Fin 8 → BabyBear),
        table ≠ 0 ∧ FreshShakeTail.Fresh (NativeShakeKernel.observed (past world).run.2 world)
          phase.pending.input phase.consumed.length ∧
        ∀ other, (past other).run = (past world).run → other ∈ event position →
          ∃ fuel, (NativeFieldVectorLaw.values babyBearModulus fuel 8 phase other).elim False
            (fun coefficients => MatrixFold.foldFirst
              (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus
                (show 2 * 8 ≤ babyBearModulus by decide)) coefficients) table = 0)) :
    law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
      if eligible (OracleProgram.runPrefix position program world).run
      then 1 / (2 : ENNReal)^216 else 0 ∂law := by
  classical
  let score (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
    if eligible packet then 1 / (2 : ENNReal)^216 else 0
  have perPosition (position : ℕ) :
      law (event position) ≤ ∫⁻ world, score (OracleProgram.runPrefix position program world).run ∂law := by
    let past := ParentFactorFiber.extend (OracleProgram.runPrefix position program)
    let replay := ParentFactorFiber.replay (OracleProgram.prefix_replay position program)
    apply OracleFiberOuterBound.score_bound replay (event position) (fun packet => score packet.1.1.1.1)
    intro world
    change (law[|{other | (past other).run = (past world).run}]) (event position) ≤
      score (OracleProgram.runPrefix position program world).run
    by_cases attained : ∃ other, (past other).run = (past world).run ∧ other ∈ event position
    · obtain ⟨priced, phase, remaining, table, nonzero, fresh, fiber⟩ := covered position world attained
      simp only [score, priced, ite_true]
      refine (FactorPosteriorMismatch.conditional_mono replay world (fun other => other ∈ event position)
        _ fiber).trans ?_
      exact (conditional_fold_zero program world dummy position phase fresh (by decide) table nonzero).trans
        width_eight_fold_rate
    · exact (FactorPosteriorMismatch.conditional_mono replay world (fun other => other ∈ event position)
        (fun _ => False) (fun other same hit => attained ⟨other, same, hit⟩)).trans (by simp)
  change law (⋃ position, event position) ≤ ∫⁻ world,
    ∑' position : ℕ, score (OracleProgram.runPrefix position program world).run ∂law
  rw [lintegral_tsum]
  · exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum perPosition)
  · intro position
    exact (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable


open InputIndexedOracle (Input) in
def linearLabel : Input := NativeTranscript.utf8 "packed linear independent challenges"

open InputIndexedOracle (Input) in
/-- Recognize the exact native width-eight linear request at the end of a key. -/
def linearReadHeader (input : Input) : Prop :=
  (TranscriptFrame.decodeAll input).bind List.getLast? =
    some (EqualityInputSeparation.fieldFrame linearLabel babyBearModulus 8)

open NativeTranscript (Transcript) in
/-- The typed linear request carries the exact prime-vector header. -/
theorem linear_request_header (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) :
    LookupInputSeparation.HasHeader babyBearModulus 8
      (NativeTranscript.beginField (NativePrimeRequest.prepare parent .vector) linearLabel babyBearModulus 8).run.1 := by
  obtain ⟨before, bytes, valid⟩ := NativeTranscriptFraming.of_extension framed
    (NativePrimeIndexExtension.prime_prepare parent .vector)
  have decoded := TranscriptFrame.decodeAll_encodeMany before valid
  rw [← bytes] at decoded
  exact EqualityInputSeparation.field_frames (NativePrimeRequest.prepare parent .vector)
    linearLabel babyBearModulus 8 ⟨before, decoded⟩ (by unfold linearLabel; decide +kernel)

open NativeTranscript (Transcript) in
/-- A literal request on a framed parent is recognized at its first read. -/
theorem linear_request_first_read_eligible {A : Type} (program : Program A) (world : World)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent)
    (first : ProgramFirstStreamRead.First program world
      (NativeTranscript.beginField (NativePrimeRequest.prepare parent .vector) linearLabel babyBearModulus 8).run.1.pending.input) :
    NativeBabyBearLookupLogBudget.lookupFactorReadEligible linearReadHeader
      (OracleProgram.runPrefix first.position program world).run := by
  have header : linearReadHeader
      (NativeTranscript.beginField (NativePrimeRequest.prepare parent .vector) linearLabel babyBearModulus 8).run.1.pending.input :=
    (linear_request_header parent framed).last
  simp [NativeBabyBearLookupLogBudget.lookupFactorReadEligible, first.active, first.positive, first.fresh, header]

open NativeTranscript (Transcript) in
/-- Completing parent and receipt metadata preserves freshness at the
literal linear coefficient key. -/
theorem linear_request_fresh_at_first {A : Type} (program : Program A) (world : World)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent)
    (first : ProgramFirstStreamRead.First program world
      (NativeTranscript.beginField (NativePrimeRequest.prepare parent .vector) linearLabel babyBearModulus 8).run.1.pending.input)
    (offset : ℕ) :
    FreshShakeTail.Fresh (NativeShakeKernel.observed
      (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) world).run.2 world)
      (NativeTranscript.beginField (NativePrimeRequest.prepare parent .vector) linearLabel babyBearModulus 8).run.1.pending.input
      offset := by
  let input := (NativeTranscript.beginField (NativePrimeRequest.prepare parent .vector) linearLabel babyBearModulus 8).run.1.pending.input
  let past := OracleProgram.runPrefix first.position program
  have header := linear_request_header parent framed
  obtain ⟨frames, decoded⟩ := header.framed
  have encoded : input = TranscriptFrame.encodeMany frames := (TranscriptFrame.decodeAll_sound _ _ decoded).2
  have parentFresh := ParentSeedCompletion.unseen past world input first.fresh header.rejected
  have unseen := ReceiptCandidateCompletion.unseen_extended (ParentSeedCompletion.extend past) world input parentFresh
    (fun raw _ => by rw [encoded]; exact NativeTranscript.receipt_not_frame_stream raw frames)
  exact FreshShakeTail.observed_fresh _ world input offset (fun position _ =>
    CausalStreamExposure.unseen_coordinates _ _ unseen position)

open NativeTranscript (Transcript) in
open OracleProgram (bind) in
/-- Draw one native packed linear pair per variable from the common bound
transcript. A suspended collector keeps its prior reads and returns no query. -/
def sampleLinear (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus) :
    (count : ℕ) → Transcript → Program (Option (PackedSumcheckSubclaim.Query BabyBear 8 count × Transcript))
  | 0, parent => .pure (some (.nil, parent))
  | count + 1, parent =>
    bind (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) fun status =>
      match status with
      | .finished state next =>
        bind (sampleLinear fuel small count next) fun result =>
          .pure (result.map fun (tail, out) =>
            (.cons (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small)
              (fun index : Fin 8 => (state.values[index.val]?.getD 0 : BabyBear))) tail, out))
      | .suspended _ => .pure none

def linearPhaseBytes : ℕ :=
  75 + linearLabel.length + (NativeTranscript.utf8 "typed request kind").length +
    (TypedFieldRequest.kindBytes .vector).length + (NativeTranscript.utf8 "field challenge kind").length +
    (NativeTranscript.utf8 "prime vector").length

def linearStepBytes : ℕ := linearPhaseBytes + 97 + linearLabel.length

open NativeTranscript (Transcript) in
private theorem linear_phase_length (parent : Transcript) :
    (NativePrimeRequest.phase babyBearModulus parent .vector linearLabel 8).pending.input.length =
      parent.input.length + linearPhaseBytes := by
  change ((NativePrimeRequest.prepare parent .vector).input ++ TranscriptFrame.encode _).length = _
  rw [NativePrimeRequest.prepare_input]
  simp only [linearPhaseBytes, TranscriptFrame.encodeMany, List.append_nil, List.length_append,
    TranscriptFrame.encode_length, TranscriptFrame.littleEndian_length]
  omega

open NativeTranscript (Transcript) in
private theorem linear_finished_length (fuel : ℕ) (parent : Transcript) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (done : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 =
      .finished state next) :
    next.input.length = parent.input.length + linearStepBytes := by
  rw [NativePrimeRequest.request_eq_collector] at done
  let phase := NativePrimeRequest.phase babyBearModulus parent .vector linearLabel 8
  obtain ⟨_, executed, result, _⟩ := NativeFieldReceipt.finished_origin babyBearModulus fuel 8
    (NativePrimeRequest.prepare parent .vector) linearLabel world state next done
  have fields := NativeTranscriptExtension.execute_fields babyBearModulus fuel
    (NativeFieldVector.initial phase 8) world
  have actual : (NativeFieldVector.execute babyBearModulus fuel (NativeFieldVector.initial phase 8) world).1 = state :=
    congrArg Prod.fst executed
  rw [actual] at fields
  rw [result]
  change (state.phase.pending.input ++ TranscriptFrame.encode
    ⟨5, state.phase.label, (NativeTranscript.receipt world state.phase.consumed).run.1⟩).length = _
  rw [List.length_append, TranscriptFrame.encode_length, NativeTranscript.receipt_length,
    fields.1, fields.2]
  change phase.pending.input.length + (17 + linearLabel.length + 80) = _
  rw [linear_phase_length]
  unfold linearStepBytes
  omega

open NativeTranscript (Transcript) in
open InputIndexedOracle (Input) in
/-- A completed typed linear round retains the full native receipt at the
end of the returned transcript, including its encoded consumed length. -/
theorem linear_finished_receipt_suffix (fuel : ℕ) (parent : Transcript) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (done : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 =
      .finished state next) :
    ∃ before : Input, next.input = before ++ (NativeTranscript.receipt world state.phase.consumed).run.1 := by
  rw [NativePrimeRequest.request_eq_collector] at done
  obtain ⟨_, _, result, _⟩ := NativeFieldReceipt.finished_origin babyBearModulus fuel 8
    (NativePrimeRequest.prepare parent .vector) linearLabel world state next done
  rw [result]
  let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
  refine ⟨state.phase.pending.input ++ (5 :: (TranscriptFrame.sized state.phase.label ++
    TranscriptFrame.littleEndian 8 receipt.length)), ?_⟩
  change state.phase.pending.input ++ TranscriptFrame.encode ⟨5, state.phase.label, receipt⟩ = _
  simp [receipt, TranscriptFrame.encode, TranscriptFrame.sized, List.append_assoc]

open NativeTranscript (Transcript) in
/-- Recover the original consumed bytes as the input to the reached
receipt read. The coefficients remain a deterministic function of them. -/
theorem linear_finished_receipt_origin (fuel : ℕ) (parent : Transcript) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (done : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 =
      .finished state next) :
    FieldConsumedReplay.Traced babyBearModulus state ∧
      state.phase.consumed ∈ ReceiptPayloadView.payloads
        (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.2 := by
  rw [NativePrimeRequest.request_eq_collector] at done ⊢
  let phase := NativePrimeRequest.phase babyBearModulus parent .vector linearLabel 8
  obtain ⟨raw, executed, _, log⟩ := NativeFieldReceipt.finished_origin babyBearModulus fuel 8
    (NativePrimeRequest.prepare parent .vector) linearLabel world state next done
  have traced := FieldConsumedReplay.execute babyBearModulus fuel (NativeFieldVector.initial phase 8) world
    (FieldConsumedReplay.initial babyBearModulus 8 phase rfl)
  have actual : (NativeFieldVector.execute babyBearModulus fuel (NativeFieldVector.initial phase 8) world).1 = state :=
    congrArg Prod.fst executed
  rw [actual] at traced
  refine ⟨traced, ?_⟩
  apply ReceiptPayloadView.observed state.phase.consumed
    (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key state.phase.consumed) 0 64) 0
  · apply List.length_pos_iff.mp
    rw [InputIndexedOracle.bytes_length]
    decide
  · change _ ∈ (run (NativeFieldVector.request babyBearModulus fuel
      (NativePrimeRequest.prepare parent .vector) linearLabel 8) world).run.2
    rw [log]
    apply List.mem_append_right
    change _ ∈ (NativeTranscript.receipt world state.phase.consumed).run.2
    rw [NativeTranscript.receipt_observations]
    exact List.mem_cons_of_mem _ List.mem_cons_self

open NativeTranscript (Transcript Observation) in
/-- The only receipt payload named by a completed typed linear round
is its own consumed string. -/
theorem linear_finished_payloads (fuel : ℕ) (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (state : NativeFieldVector.State) (next : Transcript)
    (done : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 =
      .finished state next) :
    ReceiptPayloadView.payloads
      (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.2 =
      {state.phase.consumed} := by
  classical
  have named := (linear_finished_receipt_origin fuel parent world state next done).2
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr named)
  intro payload member
  obtain ⟨entry, logged, parsed⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp member)
  rw [NativePrimeRequest.request_eq_collector] at done logged
  let phase := NativePrimeRequest.phase babyBearModulus parent .vector linearLabel 8
  obtain ⟨raw, executed, _, log⟩ := NativeFieldReceipt.finished_origin babyBearModulus fuel 8
    (NativePrimeRequest.prepare parent .vector) linearLabel world state next done
  change entry ∈ (run (NativeFieldVector.request babyBearModulus fuel
    (NativePrimeRequest.prepare parent .vector) linearLabel 8) world).run.2 at logged
  rw [log] at logged
  simp only [List.mem_append, List.mem_singleton] at logged
  rcases logged with (rfl | trial) | receipt
  · contradiction
  · have executedLog : (NativeFieldVector.execute babyBearModulus fuel
        (NativeFieldVector.initial phase 8) world).2 = raw := congrArg Prod.snd executed
    rw [← executedLog] at trial
    obtain ⟨offset, values, rfl⟩ := NativeFieldObservationScope.execute_only babyBearModulus fuel
      (NativeFieldVector.initial phase 8) world entry trial
    change (if values = [] then none else ReceiptPayloadView.read phase.pending.input) = some payload at parsed
    split at parsed
    · contradiction
    · obtain ⟨frames, decoded⟩ := (linear_request_header parent framed).framed
      have encoded := (TranscriptFrame.decodeAll_sound _ _ decoded).2
      exact False.elim (NativeTranscript.receipt_not_frame_stream payload frames
        ((FreshReceiptTargetRisk.read_sound _ _ parsed).symm.trans encoded))
  · change entry ∈ (NativeTranscript.receipt world state.phase.consumed).run.2 at receipt
    rw [NativeTranscript.receipt_observations] at receipt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at receipt
    rcases receipt with rfl | rfl
    · contradiction
    · change (if InputIndexedOracle.bytes world (NativeReceiptPrefixView.key state.phase.consumed) 0 64 = []
        then none else ReceiptPayloadView.read (NativeReceiptPrefixView.key state.phase.consumed)) = some payload at parsed
      split at parsed
      · contradiction
      · rw [ReceiptPayloadView.read_key] at parsed
        exact Finset.mem_singleton.mpr (Option.some.inj parsed).symm

open NativeTranscript (Transcript Observation) in
/-- A completed round's receipt appears in every extension of its endpoint.
A first read quoting that receipt has already named its consumed bytes,
outside the existing fresh-receipt bad event. -/
theorem linear_finished_named_of_quote {A : Type} (program : Program A) (world : World)
    (fuel : ℕ) (parent next later : Transcript) (framed : NativeTranscriptFraming.Framed parent)
    (state : NativeFieldVector.State)
    (done : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 =
      .finished state next)
    (extension : NativeTranscriptExtension.Extends next later)
    (included : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.2.Sublist
      (run program world).run.2)
    (read : ProgramFirstStreamRead.First program world later.input)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    state.phase.consumed ∈ ReceiptPayloadView.payloads (OracleProgram.runPrefix read.position program world).run.2 := by
  have collectorDone := done
  rw [NativePrimeRequest.request_eq_collector] at collectorDone included
  let phase := NativePrimeRequest.phase babyBearModulus parent .vector linearLabel 8
  obtain ⟨_, executed, returned, log⟩ := NativeFieldReceipt.finished_origin babyBearModulus fuel 8
    (NativePrimeRequest.prepare parent .vector) linearLabel world state next collectorDone
  have fields := NativeTranscriptExtension.execute_fields babyBearModulus fuel
    (NativeFieldVector.initial phase 8) world
  have computed : (NativeFieldVector.execute babyBearModulus fuel (NativeFieldVector.initial phase 8) world).1 = state :=
    congrArg Prod.fst executed
  rw [computed] at fields
  have pending : state.phase.pending = phase.pending := fields.1
  have label : state.phase.label = linearLabel := fields.2
  obtain ⟨frames, decoded⟩ := (linear_request_header parent framed).framed
  have quote := ReceiptFrameView.member world state.phase later frames
    (by rw [pending]; exact decoded) (by rw [label]; unfold linearLabel; decide +kernel)
    (returned ▸ extension)
  apply QuotedReceiptCoverage.named program world later.input state.phase read quote _ safe
  apply included.subset
  change _ ∈ (run (NativeFieldVector.request babyBearModulus fuel
    (NativePrimeRequest.prepare parent .vector) linearLabel 8) world).run.2
  rw [log]
  apply List.mem_append_right
  change _ ∈ (NativeTranscript.receipt world state.phase.consumed).run.2
  rw [NativeTranscript.receipt_observations]
  exact List.mem_cons_of_mem _ List.mem_cons_self

open NativeTranscript (Transcript) in
/-- Two completed rounds with the same returned transcript input have
the same coefficients on a receipt-completed history fiber, unless its
named receipt payloads collide. -/
theorem linear_finished_coefficients_on_receipt_fiber {A : Type}
    {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past)
    (fuel : ℕ) (parent otherParent : Transcript) (world other : World)
    (left right : NativeFieldVector.State) (next otherNext : Transcript)
    (leftDone : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 =
      .finished left next)
    (rightDone : (run (NativePrimeRequest.request babyBearModulus fuel otherParent .vector linearLabel 8) other).run.1 =
      .finished right otherNext)
    (sameInput : next.input = otherNext.input)
    (leftNamed : left.phase.consumed ∈ ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : right.phase.consumed ∈ ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run =
      (ReceiptCandidateCompletion.extend past world).run) :
    right.values = left.values ∨ ReceiptDigestFixation.Collision (past world).run.2 world := by
  obtain ⟨leftBefore, leftSuffix⟩ := linear_finished_receipt_suffix fuel parent world left next leftDone
  obtain ⟨rightBefore, rightSuffix⟩ := linear_finished_receipt_suffix fuel otherParent other right otherNext rightDone
  have sameReceipt : (NativeTranscript.receipt world left.phase.consumed).run.1 =
      (NativeTranscript.receipt other right.phase.consumed).run.1 := by
    have extract (before raw : InputIndexedOracle.Input) (w : World) :
        let message := (NativeTranscript.receipt w raw).run.1
        (before ++ message).drop ((before ++ message).length - 80) = message := by
      intro message
      have length : message.length = 80 := NativeTranscript.receipt_length w raw
      rw [List.length_append, length, Nat.add_sub_cancel, List.drop_left]
    have suffix := congrArg (fun bytes : InputIndexedOracle.Input => bytes.drop (bytes.length - 80)) sameInput
    rw [leftSuffix, rightSuffix, extract, extract] at suffix
    exact suffix
  exact ReceiptDigestFixation.coefficients_on_fiber replay world other babyBearModulus (by decide)
    left right (linear_finished_receipt_origin fuel parent world left next leftDone).1
    (linear_finished_receipt_origin fuel otherParent other right otherNext rightDone).1
    leftNamed rightNamed fiber (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ sameReceipt)

open NativeTranscript (Transcript) in
/-- Each completed linear round contributes a fixed byte extent, even when
the number of rejected coefficient candidates varies. -/
theorem sampleLinear_returned_length (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (count : ℕ) (parent : Transcript) (world : World)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (returned : Transcript)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned)) :
    returned.input.length = parent.input.length + count * linearStepBytes := by
  induction count generalizing parent returned with
  | zero =>
    have endpoints := congrArg Prod.snd (Option.some.inj accepted)
    simpa using congrArg (fun s : Transcript => s.input.length) endpoints.symm
  | succ count ih =>
    rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases head : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 with
    | suspended _ =>
      rw [head] at accepted
      change none = some (query, returned) at accepted
      contradiction
    | finished state next =>
      rw [head, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      cases tail : (run (sampleLinear fuel small count next) world).run.1 with
      | none =>
        rw [tail] at accepted
        change none = some (query, returned) at accepted
        contradiction
      | some result =>
        obtain ⟨rest, endpoint⟩ := result
        rw [tail] at accepted
        change some (_, endpoint) = some (query, returned) at accepted
        have endpoints : endpoint = returned := congrArg Prod.snd (Option.some.inj accepted)
        rw [← endpoints, ih next rest endpoint tail, linear_finished_length fuel parent world state next head,
          Nat.succ_mul]
        omega

open NativeTranscript (Transcript) in
/-- The accepted sampler extends its bound parent transcript. -/
theorem sampleLinear_returned_extends (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (count : ℕ) (parent : Transcript) (world : World)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (returned : Transcript)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned)) :
    NativeTranscriptExtension.Extends parent returned := by
  induction count generalizing parent returned with
  | zero =>
    have endpoints : parent = returned := congrArg Prod.snd (Option.some.inj accepted)
    exact endpoints ▸ NativeTranscriptExtension.Extends.refl parent
  | succ count ih =>
    rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases head : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 with
    | suspended _ =>
      rw [head] at accepted
      change none = some (query, returned) at accepted
      contradiction
    | finished state next =>
      rw [head, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      cases tail : (run (sampleLinear fuel small count next) world).run.1 with
      | none =>
        rw [tail] at accepted
        change none = some (query, returned) at accepted
        contradiction
      | some result =>
        obtain ⟨rest, endpoint⟩ := result
        rw [tail] at accepted
        change some (_, endpoint) = some (query, returned) at accepted
        have endpoints : endpoint = returned := congrArg Prod.snd (Option.some.inj accepted)
        exact endpoints ▸ (NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector linearLabel
          8 world (by unfold linearLabel; decide +kernel) state next head).trans (ih next rest endpoint tail)

open NativeTranscript (Transcript) in
/-- Equal coefficient keys on a common linear parent identify the same
round, using the byte length of the exact executed sampler prefixes. -/
theorem sampleLinear_index_eq_of_key (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (parent leftBefore rightBefore : Transcript) (world other : World) (left right : ℕ)
    (leftQuery : PackedSumcheckSubclaim.Query BabyBear 8 left)
    (rightQuery : PackedSumcheckSubclaim.Query BabyBear 8 right)
    (leftPrefix : (run (sampleLinear fuel small left parent) world).run.1 = some (leftQuery, leftBefore))
    (rightPrefix : (run (sampleLinear fuel small right parent) other).run.1 = some (rightQuery, rightBefore))
    (sameKey : (NativePrimeRequest.phase babyBearModulus leftBefore .vector linearLabel 8).pending.input =
      (NativePrimeRequest.phase babyBearModulus rightBefore .vector linearLabel 8).pending.input) :
    left = right := by
  have lengths := congrArg List.length sameKey
  rw [linear_phase_length, linear_phase_length,
    sampleLinear_returned_length fuel small left parent world leftQuery leftBefore leftPrefix,
    sampleLinear_returned_length fuel small right parent other rightQuery rightBefore rightPrefix] at lengths
  have equal : left * linearStepBytes = right * linearStepBytes := by omega
  exact Nat.eq_of_mul_eq_mul_right (by unfold linearStepBytes; omega) equal

open NativeTranscript (Transcript utf8) in
private def linearRequestFrames : List TranscriptFrame.Frame :=
  [⟨1, utf8 "typed request kind", TypedFieldRequest.kindBytes .vector⟩,
   ⟨1, utf8 "field challenge kind", utf8 "prime vector"⟩,
   ⟨4, linearLabel, TranscriptFrame.littleEndian 16 babyBearModulus ++ TranscriptFrame.littleEndian 8 8⟩]

open NativeTranscript (Transcript utf8) in
open NativeGoldLinearPhaseTrace (Located) in
/-- The coefficient header advances the ordinal of the latest native linear binding. -/
private theorem linear_pending_located {parent : Transcript} {binding : TranscriptFrame.Frame}
    {index : ℕ} (located : Located parent binding index) :
    Located (NativePrimeRequest.phase babyBearModulus parent .vector linearLabel 8).pending binding (index + 1) := by
  obtain ⟨frames, bytes, valid, scan⟩ := located
  refine ⟨frames ++ linearRequestFrames, ?_, ?_, ?_⟩
  · change ((NativePrimeRequest.prepare parent .vector).input ++ TranscriptFrame.encode _) = _
    rw [NativePrimeRequest.prepare_input, bytes, SingleOpeningExposure.encodeMany_append]
    simp only [linearRequestFrames, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]
    rfl
  · intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · simp only [linearRequestFrames, List.mem_cons, List.not_mem_nil, or_false] at added
      rcases added with rfl | rfl | rfl
      · unfold TranscriptFrame.Valid; decide +kernel
      · unfold TranscriptFrame.Valid; decide +kernel
      · constructor
        · change linearLabel.length < _
          decide +kernel
        · simp only [List.length_append, TranscriptFrame.littleEndian_length]
          decide +kernel
  · have typed : utf8 "typed request kind" ≠ NativeGoldLinearMessage.label := by decide +kernel
    have prime : utf8 "field challenge kind" ≠ NativeGoldLinearMessage.label := by decide +kernel
    change (frames ++ linearRequestFrames).foldl NativeGoldLinearFrameView.update none = _
    rw [List.foldl_append]
    change linearRequestFrames.foldl NativeGoldLinearFrameView.update
      (NativeGoldLinearFrameView.scan frames) = _
    rw [scan]
    simp [linearRequestFrames, NativeGoldLinearFrameView.update, typed, prime]

open NativeTranscript (Transcript) in
open NativeGoldLinearPhaseTrace (Located) in
private theorem linear_finished_located {parent : Transcript} {binding : TranscriptFrame.Frame}
    {index : ℕ} (located : Located parent binding index) (fuel : ℕ) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (done : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 =
      .finished state next) : Located next binding (index + 1) := by
  rw [NativePrimeRequest.request_eq_collector] at done
  obtain ⟨_, executed, result, _⟩ := NativeFieldReceipt.finished_origin babyBearModulus fuel 8
    (NativePrimeRequest.prepare parent .vector) linearLabel world state next done
  let phase := NativePrimeRequest.phase babyBearModulus parent .vector linearLabel 8
  have fields := NativeTranscriptExtension.execute_fields babyBearModulus fuel
    (NativeFieldVector.initial phase 8) world
  have actual : (NativeFieldVector.execute babyBearModulus fuel (NativeFieldVector.initial phase 8) world).1 = state :=
    congrArg Prod.fst executed
  rw [actual] at fields
  obtain ⟨frames, bytes, valid, scan⟩ := linear_pending_located located
  let receipt : TranscriptFrame.Frame := ⟨5, linearLabel, (NativeTranscript.receipt world state.phase.consumed).run.1⟩
  refine ⟨frames ++ [receipt], ?_, ?_, ?_⟩
  · rw [result]
    change state.phase.pending.input ++ TranscriptFrame.encode ⟨5, state.phase.label, _⟩ = _
    change state.phase.pending = phase.pending ∧ state.phase.label = linearLabel at fields
    change phase.pending.input = TranscriptFrame.encodeMany frames at bytes
    rw [fields.1, fields.2, SingleOpeningExposure.encodeMany_append, bytes]
    simp only [receipt, TranscriptFrame.encodeMany, List.append_nil]
    rfl
  · intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · rw [List.mem_singleton.mp added]
      constructor
      · change linearLabel.length < _
        decide +kernel
      · change (NativeTranscript.receipt world state.phase.consumed).run.1.length < _
        rw [NativeTranscript.receipt_length]
        decide +kernel
  · change (frames ++ [receipt]).foldl NativeGoldLinearFrameView.update none = _
    rw [List.foldl_append]
    change [receipt].foldl NativeGoldLinearFrameView.update (NativeGoldLinearFrameView.scan frames) = _
    rw [scan]
    simp [receipt, NativeGoldLinearFrameView.update]

open NativeTranscript (Transcript) in
open NativeGoldLinearPhaseTrace (Located) in
private theorem sampleLinear_returned_located (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (count : ℕ) (parent : Transcript) (world : World)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (returned : Transcript)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (binding : TranscriptFrame.Frame) (index : ℕ) (located : Located parent binding index) :
    Located returned binding (index + count) := by
  induction count generalizing parent returned index with
  | zero =>
    have endpoints := congrArg Prod.snd (Option.some.inj accepted)
    change parent = returned at endpoints
    rw [Nat.add_zero, ← endpoints]
    exact located
  | succ count ih =>
    rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases head : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 with
    | suspended _ =>
      rw [head] at accepted
      change none = some (query, returned) at accepted
      contradiction
    | finished state next =>
      rw [head, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      cases tail : (run (sampleLinear fuel small count next) world).run.1 with
      | none =>
        rw [tail] at accepted
        change none = some (query, returned) at accepted
        contradiction
      | some result =>
        obtain ⟨rest, endpoint⟩ := result
        rw [tail] at accepted
        change some (_, endpoint) = some (query, returned) at accepted
        have endpoints : endpoint = returned := congrArg Prod.snd (Option.some.inj accepted)
        simpa only [endpoints, Nat.add_assoc, Nat.add_comm 1 count] using
          ih next rest endpoint tail (index + 1) (linear_finished_located located fuel world state next head)

open NativeTranscript (Transcript) in
private theorem bindLinearParent_located (parent : Transcript) (data : NativeBabyBearLinearMessage.Data)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : (NativeBabyBearLinearMessage.codec.encode data).length < TranscriptFrame.lengthLimit) :
    NativeGoldLinearPhaseTrace.Located (bindLinearParent parent data)
      ⟨1, NativeBabyBearLinearMessage.label, NativeBabyBearLinearMessage.codec.encode data⟩ 0 := by
  obtain ⟨frames, bytes, valid⟩ := framed
  let binder : TranscriptFrame.Frame := ⟨1, NativeBabyBearLinearMessage.label, NativeBabyBearLinearMessage.codec.encode data⟩
  refine ⟨frames ++ [binder], ?_, ?_, ?_⟩
  · change parent.input ++ TranscriptFrame.encode binder = _
    rw [bytes, SingleOpeningExposure.encodeMany_append]
    simp only [TranscriptFrame.encodeMany, List.append_nil]
  · intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · rw [List.mem_singleton.mp added]
      exact ⟨by change NativeBabyBearLinearMessage.label.length < _; decide +kernel, fits⟩
  · simp only [NativeGoldLinearFrameView.scan, List.foldl_append, List.foldl_cons, List.foldl_nil,
      NativeGoldLinearFrameView.update, NativeBabyBearLinearMessage.label, binder, and_self, ite_true]

open NativeTranscript (Transcript) in
/-- A shared coefficient key fixes both the binding data and sampler round,
even when the two runs chose their bindings and transcript prefixes adaptively. -/
theorem sampleLinear_binding_eq_of_key (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (leftParent rightParent leftBefore rightBefore : Transcript) (world other : World)
    (leftData rightData : NativeBabyBearLinearMessage.Data) (left right : ℕ)
    (leftFramed : NativeTranscriptFraming.Framed leftParent)
    (rightFramed : NativeTranscriptFraming.Framed rightParent)
    (leftFits : (NativeBabyBearLinearMessage.codec.encode leftData).length < TranscriptFrame.lengthLimit)
    (rightFits : (NativeBabyBearLinearMessage.codec.encode rightData).length < TranscriptFrame.lengthLimit)
    (leftQuery : PackedSumcheckSubclaim.Query BabyBear 8 left)
    (rightQuery : PackedSumcheckSubclaim.Query BabyBear 8 right)
    (leftPrefix : (run (sampleLinear fuel small left (bindLinearParent leftParent leftData)) world).run.1 =
      some (leftQuery, leftBefore))
    (rightPrefix : (run (sampleLinear fuel small right (bindLinearParent rightParent rightData)) other).run.1 =
      some (rightQuery, rightBefore))
    (sameKey : (NativePrimeRequest.phase babyBearModulus leftBefore .vector linearLabel 8).pending.input =
      (NativePrimeRequest.phase babyBearModulus rightBefore .vector linearLabel 8).pending.input) :
    leftData = rightData ∧ left = right ∧
      (bindLinearParent leftParent leftData).input = (bindLinearParent rightParent rightData).input := by
  have first := NativeGoldLinearPhaseTrace.fromInput (linear_pending_located
    (sampleLinear_returned_located fuel small left _ world leftQuery leftBefore leftPrefix _ 0
      (bindLinearParent_located leftParent leftData leftFramed leftFits)))
  have second := NativeGoldLinearPhaseTrace.fromInput (linear_pending_located
    (sampleLinear_returned_located fuel small right _ other rightQuery rightBefore rightPrefix _ 0
      (bindLinearParent_located rightParent rightData rightFramed rightFits)))
  rw [sameKey] at first
  have pair := Option.some.inj (first.symm.trans second)
  have ordinal := congrArg Prod.snd pair
  have payload := congrArg (fun value : TranscriptFrame.Frame × ℕ => value.1.message) pair
  change NativeBabyBearLinearMessage.codec.encode leftData = NativeBabyBearLinearMessage.codec.encode rightData at payload
  have decoded := congrArg (NativeExactCodec.read NativeBabyBearLinearMessage.codec) payload
  rw [NativeExactCodec.read_encode, NativeExactCodec.read_encode] at decoded
  have index : left = right := by omega
  have lengths := congrArg List.length sameKey
  rw [linear_phase_length, linear_phase_length,
    sampleLinear_returned_length fuel small left _ world leftQuery leftBefore leftPrefix,
    sampleLinear_returned_length fuel small right _ other rightQuery rightBefore rightPrefix,
    index] at lengths
  have boundLength : (bindLinearParent leftParent leftData).input.length =
      (bindLinearParent rightParent rightData).input.length := by omega
  have phaseExtension (before : Transcript) : NativeTranscriptExtension.Extends before
      (NativePrimeRequest.phase babyBearModulus before .vector linearLabel 8).pending :=
    (NativePrimeIndexExtension.prime_prepare before .vector).trans
      (NativeTranscriptExtension.beginField (NativePrimeRequest.prepare before .vector)
        linearLabel babyBearModulus 8 (by unfold linearLabel; decide +kernel))
  obtain ⟨_, _, leftBytes, _⟩ :=
    (sampleLinear_returned_extends fuel small left _ world leftQuery leftBefore leftPrefix).trans
      (phaseExtension leftBefore)
  obtain ⟨_, _, rightBytes, _⟩ :=
    (sampleLinear_returned_extends fuel small right _ other rightQuery rightBefore rightPrefix).trans
      (phaseExtension rightBefore)
  rw [leftBytes, rightBytes] at sameKey
  have samePrefix := congrArg (List.take (bindLinearParent leftParent leftData).input.length) sameKey
  rw [List.take_left, boundLength, List.take_left] at samePrefix
  exact ⟨Option.some.inj decoded, index, samePrefix⟩

private theorem pure_log {A : Type} (value : A) (world : World) :
    (run (.pure value) world).run.2 = [] := rfl

open NativeTranscript (Transcript Observation) in
open InputIndexedOracle (Input) in
/-- Earlier completed rounds cannot read a framed key at or beyond the
length of their final transcript. Their coefficient keys are shorter and
their raw receipt keys have a different encoding. -/
theorem sampleLinear_unseen_long_key (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (count : ℕ) (parent : Transcript) (world : World)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (returned : Transcript)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (key : Input) (frames : List TranscriptFrame.Frame) (encoded : key = TranscriptFrame.encodeMany frames)
    (long : returned.input.length ≤ key.length) :
    CausalStreamExposure.seen (run (sampleLinear fuel small count parent) world).run.2 key = false := by
  induction count generalizing parent returned with
  | zero => rfl
  | succ count ih =>
    rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
    cases head : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 with
    | suspended _ =>
      rw [head] at accepted
      change none = some (query, returned) at accepted
      contradiction
    | finished state next =>
      rw [head] at accepted
      rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
      cases tail : (run (sampleLinear fuel small count next) world).run.1 with
      | none =>
        rw [tail] at accepted
        change none = some (query, returned) at accepted
        contradiction
      | some result =>
        obtain ⟨rest, endpoint⟩ := result
        rw [tail] at accepted
        change some (_, endpoint) = some (query, returned) at accepted
        have itsEnd : endpoint = returned := congrArg Prod.snd (Option.some.inj accepted)
        subst returned
        have earlier : CausalStreamExposure.seen (run (sampleLinear fuel small count next) world).run.2 key = false :=
          ih next rest endpoint tail long
        have shorter : (NativePrimeRequest.phase babyBearModulus parent .vector linearLabel 8).pending.input.length <
            key.length := by
          have extent := sampleLinear_returned_length fuel small count next world rest endpoint tail
          have added := linear_finished_length fuel parent world state next head
          rw [linear_phase_length]
          unfold linearStepBytes at added
          omega
        have headUnseen : CausalStreamExposure.seen
            (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.2 key = false := by
          apply List.any_eq_false.mpr
          intro entry logged
          cases entry with
          | start | hash => simp [CausalStreamExposure.touches]
          | output input offset raw =>
            rw [NativePrimeRequest.request_eq_collector] at logged
            rcases NativeFieldObservationScope.request_output_key babyBearModulus fuel
              (NativePrimeRequest.prepare parent .vector) linearLabel 8 world input raw offset logged with pending | ⟨consumed, receipt⟩
            · have apart : input ≠ key := fun same => by
                rw [← same, pending] at shorter
                exact (Nat.lt_irrefl _) shorter
              simp [CausalStreamExposure.touches, apart]
            · have apart : input ≠ key := fun same =>
                NativeTranscript.receipt_not_frame_stream consumed frames (receipt.symm.trans (same.trans encoded))
              simp [CausalStreamExposure.touches, apart]
        simp only [pure_log, List.append_nil, CausalStreamExposure.seen, List.any_append] at ⊢
        change (CausalStreamExposure.seen
          (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.2 key ||
          CausalStreamExposure.seen (run (sampleLinear fuel small count next) world).run.2 key) = false
        simp only [headUnseen, earlier, Bool.or_self]

open NativeTranscript (Transcript) in
/-- A later coefficient key quotes every receipt in its completed sampler
prefix. The existing fresh-receipt event covers any unnamed payload. -/
theorem sampleLinear_payloads_named_at_quote {A : Type} (program : Program A) (world : World)
    (fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus) (parent returned target : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (included : (run (sampleLinear fuel small count parent) world).run.2.Sublist (run program world).run.2)
    (extension : NativeTranscriptExtension.Extends returned target)
    (first : ProgramFirstStreamRead.First program world target.input)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    ReceiptPayloadView.payloads (run (sampleLinear fuel small count parent) world).run.2 ⊆
      ReceiptPayloadView.payloads (OracleProgram.runPrefix first.position program world).run.2 := by
  induction count generalizing parent returned with
  | zero => simp [sampleLinear, pure_log, ReceiptPayloadView.payloads]
  | succ count ih =>
    rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted included ⊢
    cases head : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 with
    | suspended _ =>
      rw [head] at accepted
      change none = some (query, returned) at accepted
      contradiction
    | finished state next =>
      rw [head] at accepted included
      rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted included ⊢
      cases tail : (run (sampleLinear fuel small count next) world).run.1 with
      | none =>
        rw [tail] at accepted
        change none = some (query, returned) at accepted
        contradiction
      | some result =>
        obtain ⟨rest, endpoint⟩ := result
        rw [tail] at accepted included
        change some (_, endpoint) = some (query, returned) at accepted
        have endEq : endpoint = returned := congrArg Prod.snd (Option.some.inj accepted)
        subst returned
        have headIncluded := (List.sublist_append_left _ _).trans included
        have tailIncluded := ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans included
        have extendEnd := sampleLinear_returned_extends fuel small count next world rest endpoint tail
        have named := linear_finished_named_of_quote program world fuel parent next target framed state head
          (extendEnd.trans extension) headIncluded first safe
        have headExtension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector linearLabel
          8 world (by unfold linearLabel; decide +kernel) state next head
        have tailNamed := ih next endpoint (NativeTranscriptFraming.of_extension framed headExtension)
          rest tail tailIncluded extension
        simp only [pure_log, List.append_nil, ReceiptPayloadView.append, linear_finished_payloads fuel parent world framed state next head]
        exact Finset.union_subset (Finset.singleton_subset_iff.mpr named) tailNamed

open NativeTranscript (Transcript) in
/-- Recover the exact preceding query and transcript of a returned matrix,
together with the completed typed request at that position. -/
theorem sampleLinear_pair_prefix (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (count : ℕ) (parent : Transcript) (world : World)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (returned : Transcript)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (index : ℕ) (pair : MatrixFold.Pair (F := BabyBear) (Lane := Fin 8))
    (selected : query.toList[index]? = some pair) :
    ∃ (before : Transcript) (state : NativeFieldVector.State) (next : Transcript)
      (earlier : PackedSumcheckSubclaim.Query BabyBear 8 index),
      (run (sampleLinear fuel small index parent) world).run.1 = some (earlier, before) ∧
      earlier.toList = query.toList.take index ∧
      (run (NativePrimeRequest.request babyBearModulus fuel before .vector linearLabel 8) world).run.1 =
        .finished state next ∧
      (run (NativePrimeRequest.request babyBearModulus fuel before .vector linearLabel 8) world).run.2.Sublist
        (run (sampleLinear fuel small count parent) world).run.2 ∧
      NativeTranscriptExtension.Extends parent before ∧
      pair = PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small)
        (fun i : Fin 8 => (state.values[i.val]?.getD 0 : BabyBear)) ∧
      ∃ later,
        (run (sampleLinear fuel small count parent) world).run.2 =
          (run (sampleLinear fuel small index parent) world).run.2 ++
          (run (NativePrimeRequest.request babyBearModulus fuel before .vector linearLabel 8) world).run.2 ++ later ∧
        NativeTranscriptExtension.Extends next returned := by
  induction count generalizing parent returned index with
  | zero => cases query; simp [PackedSumcheckSubclaim.Query.toList] at selected
  | succ count ih =>
    rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    have headLog : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.2.Sublist
        (run (sampleLinear fuel small (count + 1) parent) world).run.2 := by
      rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind]
      exact List.sublist_append_left _ _
    cases head : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.1 with
    | suspended _ =>
      rw [head] at accepted
      change none = some (query, returned) at accepted
      contradiction
    | finished state next =>
      rw [head, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      cases tail : (run (sampleLinear fuel small count next) world).run.1 with
      | none =>
        rw [tail] at accepted
        change none = some (query, returned) at accepted
        contradiction
      | some result =>
        obtain ⟨rest, endpoint⟩ := result
        rw [tail] at accepted
        change some (_, endpoint) = some (query, returned) at accepted
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
        cases index with
        | zero =>
          refine ⟨parent, state, next, .nil, rfl, rfl, head, headLog, NativeTranscriptExtension.Extends.refl _,
            (Option.some.inj selected).symm, (run (sampleLinear fuel small count next) world).run.2, ?_,
            sampleLinear_returned_extends fuel small count next world rest endpoint tail⟩
          simp only [sampleLinear]
          rw [OracleProgram.run_bind, ObservationReplay.run_bind, head,
            OracleProgram.run_bind, ObservationReplay.run_bind, tail]
          simp only [pure_log, List.append_nil, List.nil_append]
        | succ index =>
          obtain ⟨before, field, out, earlier, acceptedEarlier, earlierPairs, completed, observed, extension, equal, later, logEq, toEnd⟩ :=
            ih next rest endpoint tail index selected
          have tailLog : (run (sampleLinear fuel small count next) world).run.2.Sublist
              (run (sampleLinear fuel small (count + 1) parent) world).run.2 := by
            rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind, head,
              OracleProgram.run_bind, ObservationReplay.run_bind]
            exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
          have headExtension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector linearLabel
            8 world (by unfold linearLabel; decide +kernel) state next head
          refine ⟨before, field, out, .cons
            (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small)
              (fun i : Fin 8 => (state.values[i.val]?.getD 0 : BabyBear))) earlier,
            ?_, ?_, completed, observed.trans tailLog,
            headExtension.trans extension, equal, later, ?_, toEnd⟩
          · rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind, head,
              OracleProgram.run_bind, ObservationReplay.run_bind, acceptedEarlier]
            rfl
          · simp only [PackedSumcheckSubclaim.Query.toList, List.take_succ_cons, earlierPairs]
          · rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind, head,
              OracleProgram.run_bind, ObservationReplay.run_bind, tail]
            rw [show (run (sampleLinear fuel small (index + 1) parent) world).run.2 =
                (run (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world).run.2 ++
                (run (sampleLinear fuel small index next) world).run.2 from by
              rw [sampleLinear, OracleProgram.run_bind, ObservationReplay.run_bind, head,
                OracleProgram.run_bind, ObservationReplay.run_bind, acceptedEarlier]
              simp only [pure_log, List.append_nil]]
            simp only [pure_log, List.append_nil, List.append_assoc, logEq]


open NativeTranscript (Transcript) in
/-- A shared sampler endpoint fixes the completed query prefix across the
receipt-completed fiber, provided the earlier history names its consumed
receipt payloads. Full sampler observations need not occur in that history. -/
theorem sampleLinear_prefix_on_receipt_fiber {A : Type}
    {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past)
    (fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus) (parent : Transcript) (world other : World)
    (left right : PackedSumcheckSubclaim.Query BabyBear 8 count) (leftEnd rightEnd : Transcript)
    (leftDone : (run (sampleLinear fuel small count parent) world).run.1 = some (left, leftEnd))
    (rightDone : (run (sampleLinear fuel small count parent) other).run.1 = some (right, rightEnd))
    (sameEnd : leftEnd.input = rightEnd.input)
    (leftNamed : ReceiptPayloadView.payloads (run (sampleLinear fuel small count parent) world).run.2 ⊆
      ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : ReceiptPayloadView.payloads (run (sampleLinear fuel small count parent) other).run.2 ⊆
      ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run =
      (ReceiptCandidateCompletion.extend past world).run) :
    left.toList = right.toList ∨ ReceiptDigestFixation.Collision (past world).run.2 world := by
  classical
  by_cases collision : ReceiptDigestFixation.Collision (past world).run.2 world
  · exact Or.inr collision
  left
  apply List.ext_getElem
  · simp only [PackedSumcheckSubclaim.Query.length_toList]
  intro index li ri
  let leftPair := left.toList[index]
  let rightPair := right.toList[index]
  obtain ⟨lBefore, lState, lNext, lEarlier, lPrevious, _, lc, lLog, _, lPair, _, _, lSuffix⟩ :=
    sampleLinear_pair_prefix fuel small count parent world left leftEnd leftDone index leftPair
      (List.getElem?_eq_getElem li)
  obtain ⟨rBefore, rState, rNext, rEarlier, rPrevious, _, rc, rLog, _, rPair, _, _, rSuffix⟩ :=
    sampleLinear_pair_prefix fuel small count parent other right rightEnd rightDone index rightPair
      (List.getElem?_eq_getElem ri)
  have nextLength : lNext.input.length = rNext.input.length := by
    rw [linear_finished_length fuel lBefore world lState lNext lc,
      linear_finished_length fuel rBefore other rState rNext rc,
      sampleLinear_returned_length fuel small index parent world lEarlier lBefore lPrevious,
      sampleLinear_returned_length fuel small index parent other rEarlier rBefore rPrevious]
  have nextInput : lNext.input = rNext.input := by
    obtain ⟨ls, _, lEnd, _⟩ := lSuffix
    obtain ⟨rs, _, rEnd, _⟩ := rSuffix
    have same := congrArg (List.take lNext.input.length) sameEnd
    rw [lEnd, List.take_left, rEnd, nextLength, List.take_left] at same
    exact same
  have lNamed := leftNamed (ReceiptCollisionOnset.payloads_mono _ _ lLog
    (linear_finished_receipt_origin fuel lBefore world lState lNext lc).2)
  have rNamed := rightNamed (ReceiptCollisionOnset.payloads_mono _ _ rLog
    (linear_finished_receipt_origin fuel rBefore other rState rNext rc).2)
  rcases linear_finished_coefficients_on_receipt_fiber replay fuel lBefore rBefore world other
    lState rState lNext rNext lc rc nextInput lNamed rNamed fiber with equal | bad
  · change leftPair = rightPair
    rw [lPair, rPair, equal]
  · exact False.elim (collision bad)

open NativeTranscript (Transcript) in
/-- The coefficient key fixes the residual at a reconstruction stop if
the earlier history names the preceding rounds' receipt payloads. -/
theorem sampleLinear_stop_table_on_receipt_fiber {A Factor : Type}
    {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past)
    (fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus) (parent : Transcript) (world other : World)
    {query otherQuery : PackedSumcheckSubclaim.Query BabyBear 8 count}
    {relations : List (PackedLinear.Relation BabyBear Factor)}
    {sources otherSources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear}
    (left : PackedLinearFirstZero.Stop query relations sources)
    (right : PackedLinearFirstZero.Stop otherQuery relations otherSources)
    (sameSources : sources = otherSources)
    (leftBefore rightBefore : Transcript)
    (leftEarlier : PackedSumcheckSubclaim.Query BabyBear 8 left.index)
    (rightEarlier : PackedSumcheckSubclaim.Query BabyBear 8 right.index)
    (leftPrefix : (run (sampleLinear fuel small left.index parent) world).run.1 = some (leftEarlier, leftBefore))
    (rightPrefix : (run (sampleLinear fuel small right.index parent) other).run.1 = some (rightEarlier, rightBefore))
    (leftPairs : leftEarlier.toList = query.toList.take left.index)
    (rightPairs : rightEarlier.toList = otherQuery.toList.take right.index)
    (sameKey : (NativePrimeRequest.phase babyBearModulus leftBefore .vector linearLabel 8).pending.input =
      (NativePrimeRequest.phase babyBearModulus rightBefore .vector linearLabel 8).pending.input)
    (leftNamed : ReceiptPayloadView.payloads (run (sampleLinear fuel small left.index parent) world).run.2 ⊆
      ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : ReceiptPayloadView.payloads (run (sampleLinear fuel small right.index parent) other).run.2 ⊆
      ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run =
      (ReceiptCandidateCompletion.extend past world).run) :
    left.index = right.index ∧ leftBefore = rightBefore ∧
      (HEq left.table right.table ∨ ReceiptDigestFixation.Collision (past world).run.2 world) := by
  have index := sampleLinear_index_eq_of_key fuel small parent leftBefore rightBefore world other
    left.index right.index leftEarlier rightEarlier leftPrefix rightPrefix sameKey
  have input : leftBefore.input = rightBefore.input := by
    change (NativePrimeRequest.prepare leftBefore .vector).input ++ TranscriptFrame.encode _ =
      (NativePrimeRequest.prepare rightBefore .vector).input ++ TranscriptFrame.encode _ at sameKey
    rw [NativePrimeRequest.prepare_input, NativePrimeRequest.prepare_input, List.append_assoc, List.append_assoc] at sameKey
    exact List.append_cancel_right sameKey
  obtain ⟨_, _, _, profileLeft⟩ :=
    sampleLinear_returned_extends fuel small left.index parent world leftEarlier leftBefore leftPrefix
  obtain ⟨_, _, _, profileRight⟩ :=
    sampleLinear_returned_extends fuel small right.index parent other rightEarlier rightBefore rightPrefix
  have beforeEq : leftBefore = rightBefore := by
    cases leftBefore
    cases rightBefore
    congr 1
    exact profileLeft.trans profileRight.symm
  refine ⟨index, beforeEq, ?_⟩
  have samePrefix : ∃ earlier : PackedSumcheckSubclaim.Query BabyBear 8 right.index,
      (run (sampleLinear fuel small right.index parent) world).run.1 = some (earlier, leftBefore) ∧
      earlier.toList = query.toList.take right.index := by
    rw [← index]
    exact ⟨leftEarlier, leftPrefix, leftPairs⟩
  obtain ⟨earlier, captured, pairs⟩ := samePrefix
  rw [index] at leftNamed
  rcases sampleLinear_prefix_on_receipt_fiber replay fuel right.index small parent world other earlier rightEarlier
    leftBefore rightBefore captured rightPrefix input leftNamed rightNamed fiber with equal | collision
  · exact Or.inl (PackedLinearFirstZero.table_heq left right sameSources index
      (by rw [index, ← pairs, ← rightPairs]; exact equal))
  · exact Or.inr collision

open NativeTranscript (Transcript) in
/-- Project the coefficient request and its observations from the recovered prefix. -/
theorem sampleLinear_pair_origin (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (count : ℕ) (parent : Transcript) (world : World)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (returned : Transcript)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (index : ℕ) (pair : MatrixFold.Pair (F := BabyBear) (Lane := Fin 8))
    (selected : query.toList[index]? = some pair) :
    ∃ before state next,
      (run (NativePrimeRequest.request babyBearModulus fuel before .vector linearLabel 8) world).run.1 =
        .finished state next ∧
      (run (NativePrimeRequest.request babyBearModulus fuel before .vector linearLabel 8) world).run.2.Sublist
        (run (sampleLinear fuel small count parent) world).run.2 ∧
      NativeTranscriptExtension.Extends parent before ∧
      pair = PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small)
        (fun i : Fin 8 => (state.values[i.val]?.getD 0 : BabyBear)) := by
  obtain ⟨before, state, next, _, _, _, completed, observed, extension, equal, _⟩ :=
    sampleLinear_pair_prefix fuel small count parent world query returned accepted index pair selected
  exact ⟨before, state, next, completed, observed, extension, equal⟩

open NativeTranscript (Transcript Observation) in
open InputIndexedOracle (Input) in
/-- If the selected linear key is unseen through the preceding sampler
rounds, those rounds all appear before its first positive ambient read. -/
theorem sampleLinear_prefix_before_read {A : Type} (program : Program A) (world : World)
    (fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus) (parent : Transcript)
    (outer later : List Observation) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    (embedded : (run program world).run.2 =
      outer ++ (run (sampleLinear fuel small count parent) world).run.2 ++ later)
    (unseen : CausalStreamExposure.seen
      (outer ++ (run (sampleLinear fuel small count parent) world).run.2) input = false) :
    (run (sampleLinear fuel small count parent) world).run.2.Sublist
      (OracleProgram.runPrefix first.position program world).run.2 := by
  let earlier := outer ++ (run (sampleLinear fuel small count parent) world).run.2
  have ordered : earlier.length ≤ first.position := by
    by_contra! premature
    have output := first.outputAt
    rw [embedded, List.getElem?_append_left premature] at output
    have hit : CausalStreamExposure.seen earlier input = true := by
      apply List.any_eq_true.mpr
      refine ⟨_, List.mem_of_getElem? output, ?_⟩
      simp only [CausalStreamExposure.touches, decide_eq_true_eq, true_and]
      simpa only [InputIndexedOracle.bytes_length] using first.positive
    rw [unseen] at hit
    contradiction
  have initial : ((run program world).run.2.take first.position).take earlier.length = earlier := by
    rw [List.take_take, Nat.min_eq_left ordered, embedded]
    exact List.take_left
  rw [first.history]
  exact (List.sublist_append_right _ _).trans
    (initial ▸ List.take_sublist earlier.length ((run program world).run.2.take first.position))

open NativeTranscript (Transcript) in
/-- A completed sampler prefix replays exactly on an ambient read fiber
once its observations are present in the earlier ambient log. -/
theorem sampleLinear_prefix_on_fiber {A : Type} (program : Program A) (world other : World)
    (position fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus) (parent : Transcript)
    (included : (run (sampleLinear fuel small count parent) world).run.2.Sublist
      (OracleProgram.runPrefix position program world).run.2)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix position program) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run) :
    (run (sampleLinear fuel small count parent) other).run =
      (run (sampleLinear fuel small count parent) world).run := by
  let sampler := sampleLinear fuel small count parent
  let past := OracleProgram.runPrefix position program
  have same := ParentFactorFiber.old_packet past world other fiber
  apply (OracleProgram.run_replay sampler).replay world other
  intro entry member
  have agreed := (OracleProgram.prefix_replay position program).truthful other
  rw [congrArg Prod.snd same] at agreed
  exact agreed entry (included.subset member)

open NativeTranscript (Transcript) in
/-- The first-zero residual is fixed between accepted runs with the same
committed source family and a replayable earlier sampler prefix. -/
theorem sampleLinear_stop_table_on_fiber {A Factor : Type} (program : Program A) (world other : World)
    (position fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus) (parent leftEnd rightEnd : Transcript)
    {query otherQuery : PackedSumcheckSubclaim.Query BabyBear 8 count}
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, leftEnd))
    (otherAccepted : (run (sampleLinear fuel small count parent) other).run.1 = some (otherQuery, rightEnd))
    {relations : List (PackedLinear.Relation BabyBear Factor)}
    {sources otherSources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear}
    (left : PackedLinearFirstZero.Stop query relations sources)
    (right : PackedLinearFirstZero.Stop otherQuery relations otherSources)
    (sameSources : sources = otherSources) (sameIndex : left.index = right.index)
    (included : (run (sampleLinear fuel small left.index parent) world).run.2.Sublist
      (OracleProgram.runPrefix position program world).run.2)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix position program) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run) :
    HEq left.table right.table := by
  apply PackedLinearFirstZero.table_heq left right sameSources sameIndex
  obtain ⟨_, _, _, earlier, earlierAccepted, earlierPairs, _⟩ :=
    sampleLinear_pair_prefix fuel small count parent world query leftEnd accepted left.index left.pair
      (PackedLinearFirstZero.current left)
  obtain ⟨_, _, _, otherEarlier, otherEarlierAccepted, otherEarlierPairs, _⟩ :=
    sampleLinear_pair_prefix fuel small count parent other otherQuery rightEnd otherAccepted right.index right.pair
      (PackedLinearFirstZero.current right)
  have replay := congrArg Prod.fst (sampleLinear_prefix_on_fiber program world other position fuel left.index small parent
    included fiber)
  rw [sameIndex] at replay
  have transported : ∃ earlier : PackedSumcheckSubclaim.Query BabyBear 8 right.index, ∃ before,
      (run (sampleLinear fuel small right.index parent) world).run.1 = some (earlier, before) ∧
      earlier.toList = query.toList.take right.index := by
    rw [← sameIndex]
    exact ⟨earlier, _, earlierAccepted, earlierPairs⟩
  obtain ⟨samePrefix, _, samePrefixAccepted, samePrefixPairs⟩ := transported
  have sameEarlier : otherEarlier = samePrefix := congrArg Prod.fst (Option.some.inj (otherEarlierAccepted.symm.trans
    (replay.trans samePrefixAccepted)))
  rw [sameIndex, ← samePrefixPairs, ← otherEarlierPairs, sameEarlier]

open NativeTranscript (Transcript) in
/-- Two stops at the same identified key on a common sampler parent have
the same round, coefficient parent and residual on the earlier read fiber. -/
theorem sampleLinear_stop_at_key_on_fiber {A Factor : Type} (program : Program A) (world other : World)
    (position fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (parent leftEnd rightEnd leftBefore rightBefore : Transcript)
    {query otherQuery : PackedSumcheckSubclaim.Query BabyBear 8 count}
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, leftEnd))
    (otherAccepted : (run (sampleLinear fuel small count parent) other).run.1 = some (otherQuery, rightEnd))
    {relations : List (PackedLinear.Relation BabyBear Factor)}
    {sources otherSources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear}
    (left : PackedLinearFirstZero.Stop query relations sources)
    (right : PackedLinearFirstZero.Stop otherQuery relations otherSources)
    (leftEarlier : PackedSumcheckSubclaim.Query BabyBear 8 left.index)
    (rightEarlier : PackedSumcheckSubclaim.Query BabyBear 8 right.index)
    (leftPrefix : (run (sampleLinear fuel small left.index parent) world).run.1 = some (leftEarlier, leftBefore))
    (rightPrefix : (run (sampleLinear fuel small right.index parent) other).run.1 = some (rightEarlier, rightBefore))
    (sameKey : (NativePrimeRequest.phase babyBearModulus leftBefore .vector linearLabel 8).pending.input =
      (NativePrimeRequest.phase babyBearModulus rightBefore .vector linearLabel 8).pending.input)
    (sameSources : sources = otherSources)
    (included : (run (sampleLinear fuel small left.index parent) world).run.2.Sublist
      (OracleProgram.runPrefix position program world).run.2)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix position program) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run) :
    left.index = right.index ∧ leftBefore = rightBefore ∧ HEq left.table right.table := by
  have index := sampleLinear_index_eq_of_key fuel small parent leftBefore rightBefore world other
    left.index right.index leftEarlier rightEarlier leftPrefix rightPrefix sameKey
  refine ⟨index, ?_, sampleLinear_stop_table_on_fiber program world other position fuel count small
    parent leftEnd rightEnd accepted otherAccepted left right sameSources index included fiber⟩
  have replay := congrArg Prod.fst (sampleLinear_prefix_on_fiber program world other position fuel left.index
    small parent included fiber)
  have leftResult : Option.map Prod.snd (run (sampleLinear fuel small left.index parent) world).run.1 =
      some leftBefore := by rw [leftPrefix]; rfl
  have rightResult : Option.map Prod.snd (run (sampleLinear fuel small right.index parent) other).run.1 =
      some rightBefore := by rw [rightPrefix]; rfl
  rw [← index] at rightResult
  rw [replay, leftResult] at rightResult
  exact Option.some.inj rightResult

open NativeTranscript (Transcript) in
/-- The stopping fold of an accepted query witnesses the zero event at
the first positive ambient read of its literal coefficient request. -/
theorem sampleLinear_stop_first_read {A Factor : Type} (program : Program A) (world : World)
    (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus) (count : ℕ) (parent returned : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (included : (run (sampleLinear fuel small count parent) world).run.2.Sublist (run program world).run.2)
    {relations : List (PackedLinear.Relation BabyBear Factor)}
    {sources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear}
    (stop : PackedLinearFirstZero.Stop query relations sources) :
    ∃ (before : Transcript) (earlier : PackedSumcheckSubclaim.Query BabyBear 8 stop.index),
      (run (sampleLinear fuel small stop.index parent) world).run.1 = some (earlier, before) ∧
      let phase := (NativeTranscript.beginField (NativePrimeRequest.prepare before .vector)
        linearLabel babyBearModulus 8).run.1
      ∃ first : ProgramFirstStreamRead.First program world phase.pending.input,
        NativeBabyBearLookupLogBudget.lookupFactorReadEligible linearReadHeader
          (OracleProgram.runPrefix first.position program world).run ∧
        FreshShakeTail.Fresh (NativeShakeKernel.observed
          (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) world).run.2 world)
          phase.pending.input phase.consumed.length ∧
        ∃ budget, (NativeFieldVectorLaw.values babyBearModulus budget 8 phase world).elim False
          (fun coefficients => MatrixFold.foldFirst
            (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small) coefficients)
            stop.table = 0) := by
  obtain ⟨before, state, next, earlier, earlierAccepted, _, finished, observed, extension, pairEq, _⟩ :=
    sampleLinear_pair_prefix fuel small count parent world query returned accepted stop.index stop.pair
      (PackedLinearFirstZero.current stop)
  let typed := NativePrimeRequest.prepare before .vector
  let phase := (NativeTranscript.beginField typed linearLabel babyBearModulus 8).run.1
  have completed : (run (NativeFieldVector.request babyBearModulus fuel typed linearLabel 8) world).run.1 =
      .finished state next := by
    rw [NativePrimeRequest.request_eq_collector] at finished
    exact finished
  obtain ⟨raw, execution, _, log⟩ :=
    NativeFieldReceipt.finished_origin babyBearModulus fuel 8 typed linearLabel world state next completed
  have collector : NativeFieldCollectorLogs.Source babyBearModulus phase 8 state world (run program world).run.2 := by
    refine ⟨fuel, congrArg Prod.fst execution, ?_⟩
    have rawIncluded : raw.Sublist (run (NativeFieldVector.request babyBearModulus fuel typed linearLabel 8) world).run.2 := by
      rw [log]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    rw [congrArg Prod.snd execution]
    rw [NativePrimeRequest.request_eq_collector] at observed
    exact rawIncluded.trans (observed.trans included)
  have complete := NativeFieldVector.request_status babyBearModulus fuel typed linearLabel 8 world
  rw [completed] at complete
  obtain ⟨first⟩ := NativeFieldCollectorLogs.first program collector complete (by decide) (by decide)
  have beforeFramed := NativeTranscriptFraming.of_extension framed extension
  refine ⟨before, earlier, earlierAccepted, first, linear_request_first_read_eligible program world before beforeFramed first,
    linear_request_fresh_at_first program world before beforeFramed first _, ?_⟩
  exact fold_zero_of_finished_request 8 fuel typed linearLabel world state next completed small stop.table
    (pairEq ▸ stop.zero)

open NativeTranscript (Transcript) in
/-- A stopping fold whose previous receipt payloads are named
before the ambient first positive read. -/
structure ReachedLinearStop {A Factor : Type} (program : Program A) (world : World)
    (position fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus) (parent : Transcript)
    (relations : List (PackedLinear.Relation BabyBear Factor))
    (sources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear) where
  query : PackedSumcheckSubclaim.Query BabyBear 8 count
  returned : Transcript
  accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned)
  stop : PackedLinearFirstZero.Stop query relations sources
  before : Transcript
  earlier : PackedSumcheckSubclaim.Query BabyBear 8 stop.index
  earlierAccepted : (run (sampleLinear fuel small stop.index parent) world).run.1 = some (earlier, before)
  first : ProgramFirstStreamRead.First program world
    (NativePrimeRequest.phase babyBearModulus before .vector linearLabel 8).pending.input
  numbered : first.position = position
  named : ReceiptPayloadView.payloads (run (sampleLinear fuel small stop.index parent) world).run.2 ⊆
    ReceiptPayloadView.payloads (OracleProgram.runPrefix position program world).run.2
  occurred : ∃ budget,
    (NativeFieldVectorLaw.values babyBearModulus budget 8
      (NativePrimeRequest.phase babyBearModulus before .vector linearLabel 8) world).elim False
      (fun coefficients => MatrixFold.foldFirst
        (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small) coefficients)
        stop.table = 0)

open NativeTranscript (Transcript) in
/-- A stop at an earlier ambient read can be charged once the history at
that read names the preceding sampler's receipt payloads. -/
theorem sampleLinear_reached_stop_of_receipts {A Factor : Type} (program : Program A) (world : World)
    (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus) (count : ℕ) (parent returned : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (included : (run (sampleLinear fuel small count parent) world).run.2.Sublist (run program world).run.2)
    {relations : List (PackedLinear.Relation BabyBear Factor)}
    {sources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear}
    (stop : PackedLinearFirstZero.Stop query relations sources)
    (named : ∀ (before : Transcript) (earlier : PackedSumcheckSubclaim.Query BabyBear 8 stop.index),
      (run (sampleLinear fuel small stop.index parent) world).run.1 = some (earlier, before) →
      ∀ read : ProgramFirstStreamRead.First program world
        (NativePrimeRequest.phase babyBearModulus before .vector linearLabel 8).pending.input,
      ReceiptPayloadView.payloads (run (sampleLinear fuel small stop.index parent) world).run.2 ⊆
        ReceiptPayloadView.payloads (OracleProgram.runPrefix read.position program world).run.2) :
    ∃ position, Nonempty (ReachedLinearStop program world position fuel count small parent relations sources) := by
  obtain ⟨before, earlier, captured, first, _, _, occurred⟩ :=
    sampleLinear_stop_first_read program world fuel small count parent returned framed query accepted included stop
  exact ⟨first.position, ⟨⟨query, returned, accepted, stop, before, earlier, captured,
    first, rfl, named before earlier captured first, occurred⟩⟩⟩

open NativeTranscript (Transcript) in
/-- On histories without a fresh receipt quote hit, an accepted stopping
fold supplies its reached witness even if the attacker read the key
before the verifier entered the sampler. -/
theorem sampleLinear_reached_stop_of_receipt_safe {A Factor : Type} (program : Program A) (world : World)
    (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus) (count : ℕ) (parent returned : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (included : (run (sampleLinear fuel small count parent) world).run.2.Sublist (run program world).run.2)
    {relations : List (PackedLinear.Relation BabyBear Factor)}
    {sources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear}
    (stop : PackedLinearFirstZero.Stop query relations sources)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    ∃ position, Nonempty (ReachedLinearStop program world position fuel count small parent relations sources) := by
  apply sampleLinear_reached_stop_of_receipts program world fuel small count parent returned framed query
    accepted included stop
  intro before earlier captured first
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, log, _⟩ :=
    sampleLinear_pair_prefix fuel small count parent world query returned accepted stop.index stop.pair
      (PackedLinearFirstZero.current stop)
  have prior : (run (sampleLinear fuel small stop.index parent) world).run.2.Sublist (run program world).run.2 := by
    apply List.Sublist.trans _ included
    rw [log]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  have extension := (NativePrimeIndexExtension.prime_prepare before .vector).trans
    (NativeTranscriptExtension.beginField (NativePrimeRequest.prepare before .vector)
      linearLabel babyBearModulus 8 (by unfold linearLabel; decide +kernel))
  exact sampleLinear_payloads_named_at_quote program world fuel stop.index small parent before _ framed earlier
    captured prior extension first safe

open NativeTranscript (Transcript Observation) in
/-- A stop in a contiguous sampler execution supplies a reached event
whenever its coefficient key has not been read before the selected round. -/
theorem sampleLinear_reached_stop_of_unseen {A Factor : Type} (program : Program A) (world : World)
    (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus) (count : ℕ) (parent returned : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (outer later : List Observation)
    (embedded : (run program world).run.2 =
      outer ++ (run (sampleLinear fuel small count parent) world).run.2 ++ later)
    {relations : List (PackedLinear.Relation BabyBear Factor)}
    {sources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear}
    (stop : PackedLinearFirstZero.Stop query relations sources)
    (unseen : ∀ before earlier,
      (run (sampleLinear fuel small stop.index parent) world).run.1 = some (earlier, before) →
      CausalStreamExposure.seen (outer ++ (run (sampleLinear fuel small stop.index parent) world).run.2)
        (NativePrimeRequest.phase babyBearModulus before .vector linearLabel 8).pending.input = false) :
    ∃ position, Nonempty (ReachedLinearStop program world position fuel count small parent relations sources) := by
  have included : (run (sampleLinear fuel small count parent) world).run.2.Sublist (run program world).run.2 := by
    rw [embedded]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  obtain ⟨before, earlier, earlierAccepted, first, _, _, occurred⟩ :=
    sampleLinear_stop_first_read program world fuel small count parent returned framed query accepted included stop
  obtain ⟨requestBefore, _, _, _, _, _, _, _, _, _, suffix, split, _⟩ :=
    sampleLinear_pair_prefix fuel small count parent world query returned accepted stop.index stop.pair
      (PackedLinearFirstZero.current stop)
  have earlierLog := sampleLinear_prefix_before_read program world fuel stop.index small parent
    outer ((run (NativePrimeRequest.request babyBearModulus fuel requestBefore .vector linearLabel 8) world).run.2 ++
      suffix ++ later) _ first (by rw [embedded, split]; simp only [List.append_assoc])
    (unseen before earlier earlierAccepted)
  exact ⟨first.position, ⟨⟨query, returned, accepted, stop, before, earlier, earlierAccepted,
    first, rfl, ReceiptCollisionOnset.payloads_mono _ _ earlierLog, occurred⟩⟩⟩

open NativeTranscript (Transcript Observation) in
/-- For a framed sampler the only remaining pre-read condition is on the
history preceding that sampler. Its own earlier rounds cannot expose the key. -/
theorem sampleLinear_reached_stop_of_outer_unseen {A Factor : Type} (program : Program A) (world : World)
    (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus) (count : ℕ) (parent returned : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (query : PackedSumcheckSubclaim.Query BabyBear 8 count)
    (accepted : (run (sampleLinear fuel small count parent) world).run.1 = some (query, returned))
    (outer later : List Observation)
    (embedded : (run program world).run.2 =
      outer ++ (run (sampleLinear fuel small count parent) world).run.2 ++ later)
    {relations : List (PackedLinear.Relation BabyBear Factor)}
    {sources : Factor → MatrixFold.Cube count → Fin 8 → BabyBear}
    (stop : PackedLinearFirstZero.Stop query relations sources)
    (unseen : ∀ before earlier,
      (run (sampleLinear fuel small stop.index parent) world).run.1 = some (earlier, before) →
      CausalStreamExposure.seen outer
        (NativePrimeRequest.phase babyBearModulus before .vector linearLabel 8).pending.input = false) :
    ∃ position, Nonempty (ReachedLinearStop program world position fuel count small parent relations sources) := by
  apply sampleLinear_reached_stop_of_unseen program world fuel small count parent returned framed query accepted
    outer later embedded stop
  intro before earlier captured
  let phase := NativePrimeRequest.phase babyBearModulus before .vector linearLabel 8
  obtain ⟨actual, _, _, actualEarlier, actualAccepted, _, _, _, extension, _⟩ :=
    sampleLinear_pair_prefix fuel small count parent world query returned accepted stop.index stop.pair
      (PackedLinearFirstZero.current stop)
  have same : actual = before :=
    congrArg Prod.snd (Option.some.inj (actualAccepted.symm.trans captured))
  have beforeFramed := NativeTranscriptFraming.of_extension framed (same ▸ extension)
  obtain ⟨frames, decoded⟩ := (linear_request_header before beforeFramed).framed
  have encoded : phase.pending.input = TranscriptFrame.encodeMany frames :=
    (TranscriptFrame.decodeAll_sound _ _ decoded).2
  have long : before.input.length ≤ phase.pending.input.length := by
    change before.input.length ≤ (NativePrimeRequest.phase babyBearModulus before .vector linearLabel 8).pending.input.length
    rw [linear_phase_length]
    omega
  have internal := sampleLinear_unseen_long_key fuel small stop.index parent world earlier before captured
    phase.pending.input frames encoded long
  have external := unseen before earlier captured
  change CausalStreamExposure.seen outer phase.pending.input = false at external
  change CausalStreamExposure.seen
    (outer ++ (run (sampleLinear fuel small stop.index parent) world).run.2) phase.pending.input = false
  simp only [CausalStreamExposure.seen, List.any_append] at internal external ⊢
  rw [internal, external]
  rfl

open NativeTranscript (Transcript) in
/-- Price reached width-eight stops once source recovery fixes the same
committed family on each attained fiber. The event witness fixes the
eligible key and the replayed residual. -/
theorem reachedLinearStops_le_charge {A Context : Type} (Factor : Context → Type) (program : Program A)
    (dummy : NativeRootMessage.Digest) (fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (parent : World → Transcript) (framed : ∀ world, NativeTranscriptFraming.Framed (parent world))
    (context : World → Context)
    (relations : (c : Context) → List (PackedLinear.Relation BabyBear (Factor c)))
    (sources : (c : Context) → World → Factor c → MatrixFold.Cube count → Fin 8 → BabyBear)
    (event : ℕ → Set World)
    (reached : ∀ position world, world ∈ event position →
      Nonempty (ReachedLinearStop program world position fuel count small (parent world) (relations (context world)) (sources (context world) world)))
    (safe : ∀ position world, world ∈ event position → ¬ ProgramReceiptCollision.Bad program world)
    (fixed : ∀ position world other, world ∈ event position → other ∈ event position →
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run →
      ∀ (first : ReachedLinearStop program world position fuel count small (parent world) (relations (context world)) (sources (context world) world))
        (second : ReachedLinearStop program other position fuel count small (parent other) (relations (context other)) (sources (context other) other)),
        (NativePrimeRequest.phase babyBearModulus first.before .vector linearLabel 8).pending.input =
          (NativePrimeRequest.phase babyBearModulus second.before .vector linearLabel 8).pending.input →
        parent world = parent other ∧ context world = context other ∧
          sources (context world) world = sources (context world) other) :
    law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
      NativeBabyBearLookupLogBudget.lookupFactorReadScore linearReadHeader (1 / (2 : ENNReal)^216)
        (OracleProgram.runPrefix position program world).run ∂law := by
  apply width_eight_first_zeros_le_charge program dummy event
    (NativeBabyBearLookupLogBudget.lookupFactorReadEligible linearReadHeader)
  intro position world
  dsimp only
  intro attained
  obtain ⟨reference, packet, hit⟩ := attained
  obtain ⟨left⟩ := reached position reference hit
  let phase := NativePrimeRequest.phase babyBearModulus left.before .vector linearLabel 8
  have beforeExtension : NativeTranscriptExtension.Extends (parent reference) left.before := by
    obtain ⟨before, _, _, earlier, earlierAccepted, _, _, _, extension, _, _⟩ :=
      sampleLinear_pair_prefix fuel small count (parent reference) reference left.query left.returned left.accepted
        left.stop.index left.stop.pair (PackedLinearFirstZero.current left.stop)
    have same : before = left.before :=
      congrArg Prod.snd (Option.some.inj (earlierAccepted.symm.trans left.earlierAccepted))
    exact same ▸ extension
  have beforeFramed := NativeTranscriptFraming.of_extension (framed reference) beforeExtension
  have eligible := linear_request_first_read_eligible program reference left.before beforeFramed left.first
  have fresh := linear_request_fresh_at_first program reference left.before beforeFramed left.first phase.consumed.length
  rw [left.numbered] at eligible fresh
  rw [ParentFactorFiber.old_packet _ world reference packet] at eligible
  rw [congrArg Prod.snd packet] at fresh
  have freshWorld : FreshShakeTail.Fresh (NativeShakeKernel.observed
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run.2 world)
      phase.pending.input phase.consumed.length := by
    apply FreshShakeTail.observed_fresh
    intro byte after
    have absent := fresh byte after
    unfold NativeShakeKernel.observed at absent
    simp at absent
    exact absent
  refine ⟨eligible, phase, left.stop.remaining, left.stop.table, left.stop.nonzero, freshWorld, ?_⟩
  intro other same otherHit
  obtain ⟨right⟩ := reached position other otherHit
  have relative := same.trans packet.symm
  have activeLeft := left.first.active
  have activeRight := right.first.active
  rw [left.numbered] at activeLeft
  rw [right.numbered, congrArg Prod.fst (ParentFactorFiber.old_packet _ reference other relative), activeLeft] at activeRight
  have key := (OracleProgram.Program.read.inj (Sum.inl.inj activeRight)).1
  obtain ⟨parentEq, contextEq, sourceEq⟩ := fixed position reference other hit otherHit relative left right key
  have prefixPairs {F : Type} (w : World) (start : Transcript) (rel : List (PackedLinear.Relation BabyBear F))
      (src : F → MatrixFold.Cube count → Fin 8 → BabyBear)
      (witness : ReachedLinearStop program w position fuel count small start rel src) :
      witness.earlier.toList = witness.query.toList.take witness.stop.index := by
    obtain ⟨_, _, _, earlier, captured, pairs, _⟩ :=
      sampleLinear_pair_prefix fuel small count start w witness.query witness.returned witness.accepted
        witness.stop.index witness.stop.pair (PackedLinearFirstZero.current witness.stop)
    have equal : earlier = witness.earlier :=
      congrArg Prod.fst (Option.some.inj (captured.symm.trans witness.earlierAccepted))
    exact equal ▸ pairs
  generalize hParent : parent other = otherParent at right
  generalize hContext : context other = otherContext at right
  have rightParent : parent reference = otherParent := parentEq.trans hParent
  have rightContext : context reference = otherContext := contextEq.trans hContext
  cases rightParent
  cases rightContext
  obtain ⟨index, before, tableOrCollision⟩ := sampleLinear_stop_table_on_receipt_fiber
    (OracleProgram.prefix_replay position program) fuel count small (parent reference) reference other
    left.stop right.stop sourceEq
    left.before right.before left.earlier right.earlier left.earlierAccepted right.earlierAccepted
    (prefixPairs reference _ _ _ left) (prefixPairs other _ _ _ right) key left.named right.named
    (ParentFactorFiber.receipt_packet (OracleProgram.prefix_replay position program) reference other relative)
  have table : HEq left.stop.table right.stop.table := tableOrCollision.resolve_right
    (fun collision => safe position reference hit (ProgramReceiptCollision.prefix_covers program reference position collision))
  have arityLeft := MatrixFoldFirstZero.arity left.stop.cut
  have arityRight := MatrixFoldFirstZero.arity right.stop.cut
  have arity : left.stop.remaining = right.stop.remaining := by omega
  have transport (leftN rightN : ℕ) (size : leftN = rightN)
      (firstTable : MatrixFold.Cube (leftN + 1) → Fin 8 → BabyBear)
      (secondTable : MatrixFold.Cube (rightN + 1) → Fin 8 → BabyBear)
      (equal : HEq firstTable secondTable)
      (otherPhase : FieldPhase) (samePhase : phase = otherPhase)
      (zero : ∃ budget, (NativeFieldVectorLaw.values babyBearModulus budget 8 otherPhase other).elim False
        (fun coefficients => MatrixFold.foldFirst
          (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small) coefficients)
          secondTable = 0)) :
      ∃ budget, (NativeFieldVectorLaw.values babyBearModulus budget 8 phase other).elim False
        (fun coefficients => MatrixFold.foldFirst
          (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small) coefficients)
          firstTable = 0) := by
    cases size
    cases eq_of_heq equal
    cases samePhase
    exact zero
  exact transport _ _ arity _ _ table _ (congrArg
    (fun t => NativePrimeRequest.phase babyBearModulus t .vector linearLabel 8) before) right.occurred

/-- Trusted relation coefficients and indices used by the BabyBear linear
check and by the Brakedown binding. -/
abbrev LinearRelations (n : ℕ) :=
  NativePrefixCodec.Vector (NativePrefixCodec.Vector (BabyBear × Fin n))

/-- Serialize the same relation family that is evaluated by the local
check. The term order and the original commitment ordinals are retained. -/
noncomputable def linearBinding
    (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length) : NativeBabyBearLinearMessage.Data :=
  let encodeTerm (term : BabyBear × Fin roots.val.length) :
      NativeFieldRepresentation.BabyWord × NativeUsizeMessage.Usize :=
    (NativeFieldRepresentation.babyOfValue term.1,
      ⟨term.2.val, term.2.isLt.trans roots.property⟩)
  let encodeRelation (relation : NativePrefixCodec.Vector (BabyBear × Fin roots.val.length)) :
      NativePrefixCodec.Vector (NativeFieldRepresentation.BabyWord × NativeUsizeMessage.Usize) :=
    ⟨relation.val.map encodeTerm, by simpa only [List.length_map] using relation.property⟩
  (roots, ⟨relations.val.map encodeRelation, by simpa only [List.length_map] using relations.property⟩)

theorem linearBinding_roots (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length) :
    (linearBinding roots relations).1 = roots := rfl

/-- Recover the evaluated relations from a native binding. The fallback for
out-of-range indices is unreachable on bindings constructed by the verifier. -/
def linearBindingRelations (data : NativeBabyBearLinearMessage.Data) :
    List (PackedLinear.Relation BabyBear (Fin data.1.val.length)) :=
  data.2.val.map fun relation => relation.val.filterMap fun term =>
    if fits : term.2.val < data.1.val.length then
      some (NativeFieldRepresentation.babyValue term.1, ⟨term.2.val, fits⟩)
    else none

@[simp] theorem linearBindingRelations_linearBinding
    (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source) (relations : LinearRelations roots.val.length) :
    linearBindingRelations (linearBinding roots relations) = relations.val.map Subtype.val := by
  simp only [linearBindingRelations, linearBinding, List.map_map]
  apply List.map_congr_left
  intro relation _
  change (relation.val.map _).filterMap _ = relation.val
  rw [List.filterMap_map]
  induction relation.val with
  | nil => rfl
  | cons term tail ih =>
    rw [List.filterMap_cons, ih]
    simp only [Function.comp_apply, dite_eq_left term.2.isLt, NativeFieldRepresentation.babyValue_ofValue]

open NativeTranscript (Transcript) in
open OracleProgram (bind) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearSingleOpening (verifyHelperLoop) in
/-- Execute the bound query, the linear value check, and each ordered
single opening on the transcript returned by its predecessor. -/
noncomputable def verifyLinear (parameters : BatchParameters) (fieldFuel openingFuel count : ℕ)
    (countFits : count < 2 ^ 64) (parent : Transcript)
    (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length)
    (values : Fin roots.val.length → Fin 8 → BabyBear)
    (responses : Fin roots.val.length → NativeBabyBearSingleOpening.Responses)
    (columns : Fin roots.val.length → List NativeBabyBearColumnAuthentication.Column) :
    Program (Option Transcript) :=
  bind (sampleLinear fieldFuel (by decide) count (bindLinearParent parent (linearBinding roots relations))) fun sampled =>
    match sampled with
    | none => .pure none
    | some (query, next) =>
      if PackedLinear.check (relations.val.map Subtype.val) values then
        verifyHelperLoop parameters openingFuel (linearRawQuery query countFits)
          (linearOpeningItems roots.val.get values responses columns) next
      else .pure none

open NativeTranscript (Transcript) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearSingleOpening (verifyHelperLoop) in
/-- Successful linear verification exposes both executed sublogs and the
checked value predicate on their shared sampled query. -/
theorem verifyLinear_accepted {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (fieldFuel openingFuel count : ℕ) (countFits : count < 2 ^ 64)
    (parent returned : Transcript) (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length)
    (values : Fin roots.val.length → Fin 8 → BabyBear)
    (responses : Fin roots.val.length → NativeBabyBearSingleOpening.Responses)
    (columns : Fin roots.val.length → List NativeBabyBearColumnAuthentication.Column)
    (accepted : (run (verifyLinear parameters fieldFuel openingFuel count countFits parent roots relations
      values responses columns) world).run.1 = some returned)
    (included : (run (verifyLinear parameters fieldFuel openingFuel count countFits parent roots relations
      values responses columns) world).run.2.Sublist (run program world).run.2) :
    let sampler := sampleLinear fieldFuel (by decide) count (bindLinearParent parent (linearBinding roots relations))
    ∃ query next,
      (run sampler world).run.1 = some (query, next) ∧
      (run sampler world).run.2.Sublist (run program world).run.2 ∧
      PackedLinear.check (relations.val.map Subtype.val) values = true ∧
      let openings := verifyHelperLoop parameters openingFuel (linearRawQuery query countFits)
        (linearOpeningItems roots.val.get values responses columns) next
      (run openings world).run.1 = some returned ∧
      (run openings world).run.2.Sublist (run program world).run.2 := by
  intro sampler
  have sampleLog : (run sampler world).run.2.Sublist (run program world).run.2 := by
    rw [verifyLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at included
    exact (List.sublist_append_left _ _).trans included
  rw [verifyLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted included
  change (run (match (run sampler world).run.1 with
    | none => .pure none
    | some (query, next) => if PackedLinear.check (relations.val.map Subtype.val) values then
      verifyHelperLoop parameters openingFuel (linearRawQuery query countFits)
        (linearOpeningItems roots.val.get values responses columns) next else .pure none) world).run.1 =
    some returned at accepted
  cases sampled : (run sampler world).run.1 with
  | none =>
    rw [sampled] at accepted
    contradiction
  | some pair =>
    obtain ⟨query, next⟩ := pair
    rw [sampled] at accepted
    by_cases checked : PackedLinear.check (relations.val.map Subtype.val) values = true
    · simp only [checked, ite_true] at accepted
      change (run sampler world).run.2 ++ (run (match (run sampler world).run.1 with
        | none => .pure none
        | some (query, next) => if PackedLinear.check (relations.val.map Subtype.val) values then
          verifyHelperLoop parameters openingFuel (linearRawQuery query countFits)
            (linearOpeningItems roots.val.get values responses columns) next else .pure none) world).run.2 |>.Sublist
          (run program world).run.2 at included
      rw [sampled] at included
      simp only [checked, ite_true] at included
      exact ⟨query, next, rfl, sampleLog, checked, accepted, (List.sublist_append_right _ _).trans included⟩
    · simp only [checked] at accepted
      contradiction

open NativeTranscript (Transcript) in
theorem bindLinearParent_framed (parent : Transcript) (binding : NativeBabyBearLinearMessage.Data)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : (NativeBabyBearLinearMessage.codec.encode binding).length < TranscriptFrame.lengthLimit) :
    NativeTranscriptFraming.Framed (bindLinearParent parent binding) := by
  apply NativeTranscriptFraming.of_extension framed
  apply NativeTranscriptExtension.absorb
  refine ⟨?_, fits⟩
  change NativeBabyBearLinearMessage.label.length < TranscriptFrame.lengthLimit
  decide +kernel

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables) in
/-- A false bound relation passing the native linear value check yields an
incorrect opening or a reached first-zero stop on the committed sources. -/
theorem boundLinear_wrong_opening_or_reached {A : Type} (program : Program A) (world : World)
    (dummy : NativeRootMessage.Digest) (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (parent returned : Transcript) (binding : NativeBabyBearLinearMessage.Data)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : (NativeBabyBearLinearMessage.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (relations : List (PackedLinear.Relation BabyBear (Fin binding.1.val.length)))
    (query : PackedSumcheckSubclaim.Query BabyBear 8
      (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)))
    (accepted : (run (sampleLinear fuel small _ (bindLinearParent parent binding)) world).run.1 = some (query, returned))
    (included : (run (sampleLinear fuel small (left .babyBear role + (roleVariables .babyBear role - left .babyBear role))
      (bindLinearParent parent binding)) world).run.2.Sublist (run program world).run.2)
    (values : Fin binding.1.val.length → Fin 8 → BabyBear)
    (checked : PackedLinear.check relations values = true)
    (wrong : ¬ PackedLinear.Holds relations (linearReferenceSources program world role isSource dummy binding.1.val.get))
    (receiptSafe : ¬ ProgramReceiptCoverage.Bad program world) :
    (∃ factor, values factor ≠ query.fold (linearReferenceSources program world role isSource dummy binding.1.val.get factor)) ∨
      ∃ position, Nonempty (ReachedLinearStop program world position fuel
        (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) small
        (bindLinearParent parent binding) relations (linearReferenceSources program world role isSource dummy binding.1.val.get)) := by
  classical
  by_cases truthful : ∀ factor, values factor =
      query.fold (linearReferenceSources program world role isSource dummy binding.1.val.get factor)
  · have passed := PackedLinear.truthful_agreement relations
      (linearReferenceSources program world role isSource dummy binding.1.val.get) query values checked truthful
    obtain ⟨stop⟩ := PackedLinearFirstZero.stopped query relations _ wrong passed
    exact Or.inr (sampleLinear_reached_stop_of_receipt_safe program world fuel small _ (bindLinearParent parent binding)
      returned (bindLinearParent_framed parent binding framed fits) query accepted included stop receiptSafe)
  · exact Or.inl (not_forall.mp truthful)

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables message) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearLookupTerminal (HelperOpeningFailure) in
/-- Every false relation accepted by the modeled BabyBear verifier is
covered by a reached first-zero stop or an incorrect opening of one
original factor, on the same ambient execution. -/
theorem verifyLinear_failure {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (fieldFuel openingFuel : ℕ) (dummy : NativeRootMessage.Digest)
    (parent returned : Transcript) (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length)
    (values : Fin roots.val.length → Fin 8 → BabyBear)
    (responses : Fin roots.val.length → NativeBabyBearSingleOpening.Responses)
    (columns : Fin roots.val.length → List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 8)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (framed : NativeTranscriptFraming.Framed parent)
    (bindingFits : (NativeBabyBearLinearMessage.codec.encode (linearBinding roots relations)).length < TranscriptFrame.lengthLimit) :
    let count := left .babyBear role + (roleVariables .babyBear role - left .babyBear role)
    ∀ countFits : count < 2 ^ 64,
    let verifier := verifyLinear parameters fieldFuel openingFuel count countFits parent roots relations values responses columns
    (run verifier world).run.1 = some returned →
    (run verifier world).run.2.Sublist (run program world).run.2 →
    (∀ (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (i : Fin roots.val.length),
      (NativeBabyBearSingleOpening.queryBytes (roots.val.get i).2 (linearRawQuery query countFits)
        (linearRawClaim (values i))).length < TranscriptFrame.lengthLimit ∧
      (NativeBabyBearSingleOpening.responsesCodec.encode (responses i)).length < TranscriptFrame.lengthLimit) →
    ¬ ProgramReceiptCoverage.Bad program world →
    CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    ¬ PackedLinear.Holds (relations.val.map Subtype.val) (linearReferenceSources program world role isSource dummy roots.val.get) →
    HelperOpeningFailure program world parent.profile dummy ∨
      ∃ position, Nonempty (ReachedLinearStop program world position fieldFuel count (by decide)
        (bindLinearParent parent (linearBinding roots relations)) (relations.val.map Subtype.val)
        (linearReferenceSources program world role isSource dummy roots.val.get)) := by
  intro count countFits verifier accepted included fits receiptSafe rootSafe wrong
  obtain ⟨query, next, sampled, sampleLog, checked, opened, openingLog⟩ :=
    verifyLinear_accepted program world parameters fieldFuel openingFuel count countFits parent returned roots
      relations values responses columns accepted included
  rcases boundLinear_wrong_opening_or_reached program world dummy fieldFuel (by decide) role isSource parent next
    (linearBinding roots relations) framed bindingFits (relations.val.map Subtype.val) query sampled sampleLog
    values checked wrong receiptSafe with ⟨factor, falseValue⟩ | stopped
  · apply Or.inl
    have extension := sampleLinear_returned_extends fieldFuel (by decide) count
      (bindLinearParent parent (linearBinding roots relations)) world query next sampled
    have nextFramed := NativeTranscriptFraming.of_extension
      (bindLinearParent_framed parent (linearBinding roots relations) framed bindingFits) extension
    have boundExtension := NativeTranscriptExtension.absorb parent 1 NativeBabyBearLinearMessage.label
      (NativeBabyBearLinearMessage.codec.encode (linearBinding roots relations)) (by
        refine ⟨?_, bindingFits⟩
        change NativeBabyBearLinearMessage.label.length < TranscriptFrame.lengthLimit
        decide +kernel)
    obtain ⟨_, _, _, profile⟩ := boundExtension.trans extension
    rw [← profile]
    exact linearOpeningLoop_failure program world parameters role isSource openingFuel dummy roots.val.get factor
      query values responses columns next returned built widthEq leftEq blocksEq power quota nextFramed
      countFits (fits query) opened openingLog rootSafe falseValue
  · exact Or.inr stopped

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables) in
/-- The native key fixes the ordered commitments and the bound parent
on each attained fiber, including when the commitment arity is adaptive. -/
theorem adaptiveBindingLinearStopsOnFiber_le_charge {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (parent : World → Transcript) (binding : World → NativeBabyBearLinearMessage.Data)
    (framed : ∀ world, NativeTranscriptFraming.Framed (parent world))
    (profile : ∀ position world other input,
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) other).run =
        (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run →
      CausalStreamExposure.firstRead OracleProgramMachine.step
        (OracleProgram.runPrefix position program world).run = some input →
      (parent world).profile = (parent other).profile)
    (fits : ∀ world, (NativeBabyBearLinearMessage.codec.encode (binding world)).length < TranscriptFrame.lengthLimit)
    (relations : (data : NativeBabyBearLinearMessage.Data) → List (PackedLinear.Relation BabyBear (Fin data.1.val.length)))
    (event : ℕ → Set World)
    (reached : ∀ position world, world ∈ event position →
      Nonempty (ReachedLinearStop program world position fuel
        (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) small
        (bindLinearParent (parent world) (binding world)) (relations (binding world)) (linearReferenceSources program world role isSource dummy (binding world).1.val.get)))
    (receiptSafe : ∀ position world, world ∈ event position → ¬ ProgramReceiptCollision.Bad program world)
    (rootSafe : ∀ position world, world ∈ event position →
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
      NativeBabyBearLookupLogBudget.lookupFactorReadScore linearReadHeader (1 / (2 : ENNReal)^216)
        (OracleProgram.runPrefix position program world).run ∂law := by
  apply reachedLinearStops_le_charge (fun (data : NativeBabyBearLinearMessage.Data) => Fin data.1.val.length)
    program dummy fuel _ small (fun world => bindLinearParent (parent world) (binding world))
    (fun world => bindLinearParent_framed (parent world) (binding world) (framed world) (fits world))
    binding relations (fun data world => linearReferenceSources program world role isSource dummy data.1.val.get)
    event reached receiptSafe
  intro position world other member otherMember fiber witness second key
  obtain ⟨bindingEq, _, input⟩ := sampleLinear_binding_eq_of_key fuel small (parent world) (parent other)
    witness.before second.before world other (binding world) (binding other) witness.stop.index second.stop.index
    (framed world) (framed other) (fits world) (fits other) witness.earlier second.earlier
    witness.earlierAccepted second.earlierAccepted key
  have sameParent : bindLinearParent (parent world) (binding world) = bindLinearParent (parent other) (binding other) := by
    cases hleft : bindLinearParent (parent world) (binding world)
    cases hright : bindLinearParent (parent other) (binding other)
    rw [hleft, hright] at input
    have selected := witness.first.selected
    rw [witness.numbered] at selected
    have sameProfile := profile position world other _ fiber selected
    change (bindLinearParent (parent world) (binding world)).profile = (bindLinearParent (parent other) (binding other)).profile at sameProfile
    rw [hleft, hright] at sameProfile
    congr
  refine ⟨sameParent, bindingEq, ?_⟩
  have earlier := sampleLinear_returned_extends fuel small witness.stop.index (bindLinearParent (parent world) (binding world))
    world witness.earlier witness.before witness.earlierAccepted
  have phase := (NativePrimeIndexExtension.prime_prepare witness.before .vector).trans
    (NativeTranscriptExtension.beginField (NativePrimeRequest.prepare witness.before .vector)
      linearLabel babyBearModulus 8 (by unfold linearLabel; decide +kernel))
  apply linearReferenceSources_on_bound_fiber program world other role isSource dummy (parent world) _ (binding world)
    (framed world) (fits world) (earlier.trans phase) witness.first
  · rw [witness.numbered]
    exact fiber
  · exact rootSafe position world member
  · exact rootSafe position other otherMember

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables) in
theorem adaptiveBindingLinearStops_le_charge {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (parent : World → Transcript) (binding : World → NativeBabyBearLinearMessage.Data)
    (framed : ∀ world, NativeTranscriptFraming.Framed (parent world))
    (profile : ∀ world other, (parent world).profile = (parent other).profile)
    (fits : ∀ world, (NativeBabyBearLinearMessage.codec.encode (binding world)).length < TranscriptFrame.lengthLimit)
    (relations : (data : NativeBabyBearLinearMessage.Data) → List (PackedLinear.Relation BabyBear (Fin data.1.val.length)))
    (event : ℕ → Set World)
    (reached : ∀ position world, world ∈ event position →
      Nonempty (ReachedLinearStop program world position fuel
        (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) small
        (bindLinearParent (parent world) (binding world)) (relations (binding world)) (linearReferenceSources program world role isSource dummy (binding world).1.val.get)))
    (receiptSafe : ∀ position world, world ∈ event position → ¬ ProgramReceiptCollision.Bad program world)
    (rootSafe : ∀ position world, world ∈ event position →
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
      NativeBabyBearLookupLogBudget.lookupFactorReadScore linearReadHeader (1 / (2 : ENNReal)^216)
        (OracleProgram.runPrefix position program world).run ∂law :=
  adaptiveBindingLinearStopsOnFiber_le_charge program dummy fuel small role isSource parent binding framed
    (fun _ world other _ _ _ => profile world other) fits relations event reached receiptSafe rootSafe

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables) in
/-- Charge the stopping events of the evaluated BabyBear relation lists
while allowing both the commitment list and the relations to vary by run. -/
theorem adaptiveLinearRelationsStopsOnFiber_le_charge {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (parent : World → Transcript) (roots : World → NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (framed : ∀ world, NativeTranscriptFraming.Framed (parent world))
    (profile : ∀ position world other input,
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) other).run =
        (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run →
      CausalStreamExposure.firstRead OracleProgramMachine.step
        (OracleProgram.runPrefix position program world).run = some input →
      (parent world).profile = (parent other).profile)
    (relations : ∀ world, LinearRelations (roots world).val.length)
    (fits : ∀ world, (NativeBabyBearLinearMessage.codec.encode (linearBinding (roots world) (relations world))).length <
      TranscriptFrame.lengthLimit)
    (event : ℕ → Set World)
    (reached : ∀ position world, world ∈ event position →
      Nonempty (ReachedLinearStop program world position fuel
        (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) small
        (bindLinearParent (parent world) (linearBinding (roots world) (relations world))) ((relations world).val.map Subtype.val)
        (linearReferenceSources program world role isSource dummy (roots world).val.get)))
    (receiptSafe : ∀ position world, world ∈ event position → ¬ ProgramReceiptCollision.Bad program world)
    (rootSafe : ∀ position world, world ∈ event position →
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
      NativeBabyBearLookupLogBudget.lookupFactorReadScore linearReadHeader (1 / (2 : ENNReal)^216)
        (OracleProgram.runPrefix position program world).run ∂law := by
  apply adaptiveBindingLinearStopsOnFiber_le_charge program dummy fuel small role isSource parent
    (fun world => linearBinding (roots world) (relations world)) framed profile fits linearBindingRelations event
    _ receiptSafe rootSafe
  intro position world member
  simpa only [linearBindingRelations_linearBinding, linearBinding_roots] using reached position world member

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables) in
theorem adaptiveLinearRelationsStops_le_charge {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (parent : World → Transcript) (roots : World → NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (framed : ∀ world, NativeTranscriptFraming.Framed (parent world))
    (profile : ∀ world other, (parent world).profile = (parent other).profile)
    (relations : ∀ world, LinearRelations (roots world).val.length)
    (fits : ∀ world, (NativeBabyBearLinearMessage.codec.encode (linearBinding (roots world) (relations world))).length <
      TranscriptFrame.lengthLimit)
    (event : ℕ → Set World)
    (reached : ∀ position world, world ∈ event position →
      Nonempty (ReachedLinearStop program world position fuel
        (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) small
        (bindLinearParent (parent world) (linearBinding (roots world) (relations world))) ((relations world).val.map Subtype.val)
        (linearReferenceSources program world role isSource dummy (roots world).val.get)))
    (receiptSafe : ∀ position world, world ∈ event position → ¬ ProgramReceiptCollision.Bad program world)
    (rootSafe : ∀ position world, world ∈ event position →
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
      NativeBabyBearLookupLogBudget.lookupFactorReadScore linearReadHeader (1 / (2 : ENNReal)^216)
        (OracleProgram.runPrefix position program world).run ∂law :=
  adaptiveLinearRelationsStopsOnFiber_le_charge program dummy fuel small role isSource parent roots framed
    (fun _ world other _ _ _ => profile world other) relations fits event reached receiptSafe rootSafe

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables) in
/-- A trusted profile and the native coefficient key suffice to charge
stops after a world-dependent choice of transcript prefix. -/
theorem adaptiveParentLinearStops_le_charge {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (parent : World → Transcript) (binding : NativeBabyBearLinearMessage.Data)
    (framed : ∀ world, NativeTranscriptFraming.Framed (parent world))
    (profile : ∀ world other, (parent world).profile = (parent other).profile)
    (fits : (NativeBabyBearLinearMessage.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (relations : List (PackedLinear.Relation BabyBear (Fin binding.1.val.length)))
    (event : ℕ → Set World)
    (reached : ∀ position world, world ∈ event position →
      Nonempty (ReachedLinearStop program world position fuel
        (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) small
        (bindLinearParent (parent world) binding) relations (linearReferenceSources program world role isSource dummy binding.1.val.get)))
    (receiptSafe : ∀ position world, world ∈ event position → ¬ ProgramReceiptCollision.Bad program world)
    (rootSafe : ∀ position world, world ∈ event position →
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
      NativeBabyBearLookupLogBudget.lookupFactorReadScore linearReadHeader (1 / (2 : ENNReal)^216)
        (OracleProgram.runPrefix position program world).run ∂law := by
  apply reachedLinearStops_le_charge (fun (_ : Unit) => Fin binding.1.val.length) program dummy fuel _ small
    (fun world => bindLinearParent (parent world) binding)
    (fun world => bindLinearParent_framed (parent world) binding (framed world) fits)
    (fun _ => ()) (fun _ => relations) (fun _ world => linearReferenceSources program world role isSource dummy binding.1.val.get)
    event reached receiptSafe
  intro position world other member otherMember fiber witness second key
  obtain ⟨_, _, input⟩ := sampleLinear_binding_eq_of_key fuel small (parent world) (parent other)
    witness.before second.before world other binding binding witness.stop.index second.stop.index
    (framed world) (framed other) fits fits witness.earlier second.earlier
    witness.earlierAccepted second.earlierAccepted key
  have sameParent : bindLinearParent (parent world) binding = bindLinearParent (parent other) binding := by
    cases hleft : bindLinearParent (parent world) binding
    cases hright : bindLinearParent (parent other) binding
    rw [hleft, hright] at input
    have sameProfile := profile world other
    change (bindLinearParent (parent world) binding).profile = (bindLinearParent (parent other) binding).profile at sameProfile
    rw [hleft, hright] at sameProfile
    congr
  refine ⟨sameParent, rfl, ?_⟩
  have earlier := sampleLinear_returned_extends fuel small witness.stop.index (bindLinearParent (parent world) binding)
    world witness.earlier witness.before witness.earlierAccepted
  have phase := (NativePrimeIndexExtension.prime_prepare witness.before .vector).trans
    (NativeTranscriptExtension.beginField (NativePrimeRequest.prepare witness.before .vector)
      linearLabel babyBearModulus 8 (by unfold linearLabel; decide +kernel))
  apply linearReferenceSources_on_bound_fiber program world other role isSource dummy (parent world) _ binding
    (framed world) fits (earlier.trans phase) witness.first
  · rw [witness.numbered]
    exact fiber
  · exact rootSafe position world member
  · exact rootSafe position other otherMember

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables) in
/-- The Brakedown binding discharges source agreement for reached stops.
Its ordered roots and the existing root-safety condition fix the sources
at the first read, even if that read belongs to the attacker. -/
theorem boundLinearStops_le_charge {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (fuel : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (parent : Transcript) (binding : NativeBabyBearLinearMessage.Data)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : (NativeBabyBearLinearMessage.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (relations : List (PackedLinear.Relation BabyBear (Fin binding.1.val.length)))
    (event : ℕ → Set World)
    (reached : ∀ position world, world ∈ event position →
      Nonempty (ReachedLinearStop program world position fuel
        (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) small
        (bindLinearParent parent binding) relations (linearReferenceSources program world role isSource dummy binding.1.val.get)))
    (receiptSafe : ∀ position world, world ∈ event position → ¬ ProgramReceiptCollision.Bad program world)
    (rootSafe : ∀ position world, world ∈ event position →
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
      NativeBabyBearLookupLogBudget.lookupFactorReadScore linearReadHeader (1 / (2 : ENNReal)^216)
        (OracleProgram.runPrefix position program world).run ∂law := by
  exact adaptiveParentLinearStops_le_charge program dummy fuel small role isSource
    (fun _ => parent) binding (fun _ => framed) (fun _ _ => rfl) fits relations event reached receiptSafe rootSafe

open NativeBabyBearLookupLogBudget (LookupFactorKeyBudget) in
open NativeTranscript (Transcript) in
/-- A linear vector request uses at most one matching key, even on rejection
or suspension. The consumed-byte receipt key cannot carry the field header. -/
theorem linear_request_key_budget (fuel : ℕ) (parent : Transcript) (world : World) :
    LookupFactorKeyBudget (NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8) world linearReadHeader 1 := by
  classical
  let key := (NativeTranscript.beginField (NativePrimeRequest.prepare parent .vector) linearLabel babyBearModulus 8).run.1.pending.input
  refine ⟨{key}, by simp, ?_⟩
  intro input offset raw header _ observed
  rw [NativePrimeRequest.request_eq_collector] at observed
  rcases NativeFieldObservationScope.request_output_key babyBearModulus fuel (NativePrimeRequest.prepare parent .vector)
    linearLabel 8 world
    input raw offset observed with same | ⟨consumed, receipt⟩
  · exact Finset.mem_singleton.mpr same
  · unfold linearReadHeader at header
    cases decoded : TranscriptFrame.decodeAll input with
    | none => simp [decoded] at header
    | some frames =>
      have encoded := (TranscriptFrame.decodeAll_sound input frames decoded).2
      exact False.elim (NativeTranscript.receipt_not_frame_stream _ _ (receipt.symm.trans encoded))

open NativeBabyBearLookupLogBudget (LookupFactorKeyBudget) in
open NativeTranscript (Transcript) in
/-- The sampler pays one distinct linear key per source variable across
all execution paths, independently of coefficient retries. -/
theorem sampleLinear_key_budget (fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (parent : Transcript) (world : World) :
    LookupFactorKeyBudget (sampleLinear fuel small count parent) world linearReadHeader count := by
  induction count generalizing parent with
  | zero => exact LookupFactorKeyBudget.pure _ _ _ _
  | succ count ih =>
    suffices bound : LookupFactorKeyBudget (sampleLinear fuel small (count + 1) parent) world
        linearReadHeader (1 + count) from bound.weaken (by omega)
    rw [sampleLinear]
    apply LookupFactorKeyBudget.bind _ _ world linearReadHeader 1 count (linear_request_key_budget fuel parent world)
    split
    · rename_i state next _
      apply LookupFactorKeyBudget.bind _ _ world linearReadHeader count 0 (ih next)
      exact LookupFactorKeyBudget.pure _ _ _ _
    · exact LookupFactorKeyBudget.pure _ _ _ _

open NativeTranscript (Transcript) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
open NativeBabyBearSingleIndexCut (ColumnKeyBudget) in
/-- The linear sampler contributes neither a Brakedown field key nor a
single-opening column key. Its own coefficient keys are charged separately. -/
theorem sampleLinear_opening_budgets (fuel count : ℕ) (small : 2 * 8 ≤ babyBearModulus)
    (parent : Transcript) (world : World) (profile : NativeRootMessage.Digest)
    (framed : NativeTranscriptFraming.Framed parent) :
    OpeningKeyBudget profile (sampleLinear fuel small count parent) world 0 ∧
      ColumnKeyBudget (sampleLinear fuel small count parent) world 0 := by
  induction count generalizing parent with
  | zero => exact ⟨OpeningKeyBudget.pure profile _ world 0, ColumnKeyBudget.pure _ world 0⟩
  | succ count ih =>
    let request := NativePrimeRequest.request babyBearModulus fuel parent .vector linearLabel 8
    have labelFits : linearLabel.length < TranscriptFrame.lengthLimit := by unfold linearLabel; decide +kernel
    have typed := NativeTranscriptFraming.of_extension framed (NativePrimeIndexExtension.prime_prepare parent .vector)
    have fields : OpeningKeyBudget profile request world 0 :=
      OpeningKeyBudget.otherField profile babyBearModulus fuel parent .vector linearLabel 8 labelFits
        (by unfold linearLabel; decide +kernel) (by unfold linearLabel; decide +kernel) world typed
    have indices : ColumnKeyBudget request world 0 := by
      obtain ⟨keys, size, covered⟩ := NativeFinalColumnWork.field_request_index_free babyBearModulus fuel
        parent .vector linearLabel 8 labelFits world typed
      refine ⟨keys, size, ?_⟩
      intro input quote offset bytes parsed _ observed
      obtain ⟨index, decoded, _⟩ := Option.bind_eq_some_iff.mp parsed
      exact covered input offset bytes (by simp [decoded]) observed
    simp only [sampleLinear]
    constructor
    · let finish : NativeFieldVector.Status → Program
          (Option (PackedSumcheckSubclaim.Query BabyBear 8 (count + 1) × Transcript))
        | .finished state next =>
          OracleProgram.bind (sampleLinear fuel small count next) fun result =>
            .pure (result.map fun (tail, out) =>
              (.cons (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes babyBearModulus small)
                (fun index : Fin 8 => (state.values[index.val]?.getD 0 : BabyBear))) tail, out))
        | .suspended _ => .pure none
      have total : OpeningKeyBudget profile (OracleProgram.bind request finish) world (0 + 0) := by
        apply OpeningKeyBudget.bind profile world request finish 0 0 fields
        cases completed : (run request world).run.1 with
        | suspended => exact OpeningKeyBudget.pure profile _ world 0
        | finished state next =>
          have extension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector
            linearLabel 8 world labelFits state next completed
          have tail : OpeningKeyBudget profile (finish (.finished state next)) world (0 + 0) := by
            apply OpeningKeyBudget.bind profile world _ _ 0 0
              (ih next (NativeTranscriptFraming.of_extension framed extension)).1
            exact OpeningKeyBudget.pure profile _ world 0
          simpa only [zero_add] using tail
      simpa only [zero_add] using total
    · apply ColumnKeyBudget.bind request _ world 0 0 indices
      split
      · next state next completed =>
          have extension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector
            linearLabel 8 world labelFits state next completed
          exact ColumnKeyBudget.bind _ _ world 0 0
            (ih next (NativeTranscriptFraming.of_extension framed extension)).2 (ColumnKeyBudget.pure _ world 0)
      · exact ColumnKeyBudget.pure _ world 0

open NativeTranscript (Transcript) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleRate) in
open NativeBabyBearSingleIndexCut (ColumnKeyBudget FieldBeforeIndex) in
open NativeBabyBearSingleOpening (verifyHelperLoop queryBytes responsesCodec) in
open NativeBabyBearColumnChecks (BatchParameters) in
/-- The composed verifier charges one opening field trial and at most one
column key per original factor. Accepted runs preserve field-before-index
order, including the preceding linear sampler. -/
theorem verifyLinear_opening_budgets (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role)
    (fieldFuel openingFuel count : ℕ) (countFits : count < 2 ^ 64)
    (parent : Transcript) (world : World) (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length)
    (values : Fin roots.val.length → Fin 8 → BabyBear)
    (responses : Fin roots.val.length → NativeBabyBearSingleOpening.Responses)
    (columns : Fin roots.val.length → List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (quota : 544 ≤ parameters.queries.val)
    (framed : NativeTranscriptFraming.Framed parent)
    (bindingFits : (NativeBabyBearLinearMessage.codec.encode (linearBinding roots relations)).length < TranscriptFrame.lengthLimit)
    (fits : ∀ (query : PackedSumcheckSubclaim.Query BabyBear 8 count) i,
      (queryBytes (roots.val.get i).2 (linearRawQuery query countFits) (linearRawClaim (values i))).length <
        TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode (responses i)).length < TranscriptFrame.lengthLimit) :
    let verifier := verifyLinear parameters fieldFuel openingFuel count countFits parent roots relations values responses columns
    OpeningKeyBudget parent.profile verifier world ((roots.val.length : ENNReal) * roleRate role) ∧
      ColumnKeyBudget verifier world roots.val.length ∧
      (∀ returned, (run verifier world).run.1 = some returned → FieldBeforeIndex parent.profile (run verifier world).run.2) := by
  intro verifier
  let bound := bindLinearParent parent (linearBinding roots relations)
  let sampler := sampleLinear fieldFuel (by decide) count bound
  have boundFramed := bindLinearParent_framed parent (linearBinding roots relations) framed bindingFits
  obtain ⟨field, column⟩ := sampleLinear_opening_budgets fieldFuel count (by decide) bound world parent.profile boundFramed
  let items := linearOpeningItems roots.val.get values responses columns
  have itemCount : items.length = roots.val.length := List.length_ofFn
  have itemFits (query : PackedSumcheckSubclaim.Query BabyBear 8 count) : ∀ item ∈ items,
      (queryBytes item.root (linearRawQuery query countFits) item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit := by
    intro item member
    change item ∈ List.ofFn _ at member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact fits query i
  have nextFramed (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (next : Transcript)
      (sampled : (run sampler world).run.1 = some (query, next)) : NativeTranscriptFraming.Framed next :=
    NativeTranscriptFraming.of_extension boundFramed
      (sampleLinear_returned_extends fieldFuel (by decide) count bound world query next sampled)
  have nextProfile (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (next : Transcript)
      (sampled : (run sampler world).run.1 = some (query, next)) : next.profile = parent.profile := by
    obtain ⟨_, _, _, equal⟩ := sampleLinear_returned_extends fieldFuel (by decide) count bound world query next sampled
    exact equal
  constructor
  · dsimp only [verifier, verifyLinear]
    rw [← zero_add ((roots.val.length : ENNReal) * roleRate role)]
    apply OpeningKeyBudget.bind parent.profile world sampler _ 0 _ field
    split
    · exact OpeningKeyBudget.pure _ _ world _
    · next query next sampled =>
      split
      · have budget := OpeningKeyBudget.helperLoop parameters openingFuel role built
          (linearRawQuery query countFits) items (itemFits query) next (nextFramed query next sampled) world
        rwa [nextProfile query next sampled, itemCount] at budget
      · exact OpeningKeyBudget.pure _ _ world _
  constructor
  · suffices covered : ColumnKeyBudget verifier world (0 + roots.val.length) by
      simpa only [Nat.zero_add] using covered
    dsimp only [verifier, verifyLinear]
    apply ColumnKeyBudget.bind sampler _ world 0 roots.val.length column
    split
    · exact ColumnKeyBudget.pure _ world _
    · next query next sampled =>
      split
      · have budget := ColumnKeyBudget.helperLoop parameters openingFuel (linearRawQuery query countFits) items
          (itemFits query) next (nextFramed query next sampled) world
        rwa [itemCount] at budget
      · exact ColumnKeyBudget.pure _ world _
  · intro returned accepted
    rw [show verifier = verifyLinear parameters fieldFuel openingFuel count countFits parent roots relations values responses columns from rfl,
      verifyLinear, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
    have noIndex := NativeBabyBearSingleIndexCut.fieldBeforeIndex_of_zero_column_budget parent.profile sampler world column
    cases sampled : (run sampler world).run.1 with
    | none =>
      change (run (match (run sampler world).run.1 with
        | none => .pure none
        | some (q, next) =>
          if PackedLinear.check (relations.val.map Subtype.val) values then
            verifyHelperLoop parameters openingFuel (linearRawQuery q countFits) items next else .pure none) world).run.1 =
        some returned at accepted
      rw [sampled] at accepted
      contradiction
    | some result =>
      obtain ⟨query, next⟩ := result
      change (run (match (run sampler world).run.1 with
        | none => .pure none
        | some (q, next) =>
          if PackedLinear.check (relations.val.map Subtype.val) values then
            verifyHelperLoop parameters openingFuel (linearRawQuery q countFits) items next else .pure none) world).run.1 =
        some returned at accepted
      rw [sampled] at accepted
      by_cases checked : PackedLinear.check (relations.val.map Subtype.val) values = true
      · simp only [checked, ite_true] at accepted ⊢
        have ordered := NativeBabyBearSingleIndexCut.accepted_helperLoop_fieldBeforeIndex parameters role openingFuel
          (linearRawQuery query countFits) items next returned world built width quota (nextFramed query next sampled)
          (itemFits query) accepted
        rw [nextProfile query next sampled] at ordered
        exact noIndex.append ordered
      · simp only [checked] at accepted
        contradiction

open NativeTranscript (Transcript) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearSingleOpening (queryBytes responsesCodec) in
open NativeBabyBearLookupLogBudget (LookupFactorKeyBudget singleOpeningLoop_other_field_key_free) in
/-- The full linear verifier uses at most one coefficient key per variable.
The subsequent opening loop reads only its separate field and index keys. -/
theorem verifyLinear_coefficient_key_budget (parameters : BatchParameters)
    (fieldFuel openingFuel count : ℕ) (countFits : count < 2 ^ 64)
    (parent : Transcript) (world : World) (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length)
    (values : Fin roots.val.length → Fin 8 → BabyBear)
    (responses : Fin roots.val.length → NativeBabyBearSingleOpening.Responses)
    (columns : Fin roots.val.length → List NativeBabyBearColumnAuthentication.Column)
    (framed : NativeTranscriptFraming.Framed parent)
    (bindingFits : (NativeBabyBearLinearMessage.codec.encode (linearBinding roots relations)).length < TranscriptFrame.lengthLimit)
    (fits : ∀ (query : PackedSumcheckSubclaim.Query BabyBear 8 count) i,
      (queryBytes (roots.val.get i).2 (linearRawQuery query countFits) (linearRawClaim (values i))).length <
        TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode (responses i)).length < TranscriptFrame.lengthLimit) :
    LookupFactorKeyBudget (verifyLinear parameters fieldFuel openingFuel count countFits parent roots relations
      values responses columns) world linearReadHeader count := by
  let bound := bindLinearParent parent (linearBinding roots relations)
  let sampler := sampleLinear fieldFuel (by decide) count bound
  have framedBound := bindLinearParent_framed parent (linearBinding roots relations) framed bindingFits
  unfold verifyLinear
  apply LookupFactorKeyBudget.bind sampler _ world linearReadHeader count 0
    (sampleLinear_key_budget fieldFuel count (by decide) bound world)
  split
  · exact LookupFactorKeyBudget.pure _ world _ _
  · next query next sampled =>
    split
    · have extension := sampleLinear_returned_extends fieldFuel (by decide) count bound world query next sampled
      apply singleOpeningLoop_other_field_key_free (EqualityInputSeparation.fieldFrame linearLabel babyBearModulus 8)
        rfl (by unfold linearLabel; decide +kernel) (by unfold linearLabel; decide +kernel)
        parameters openingFuel _ _ next world (NativeTranscriptFraming.of_extension framedBound extension)
      intro item member
      change item ∈ List.ofFn _ at member
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact fits query i
    · exact LookupFactorKeyBudget.pure _ world _ _

open scoped Classical in
open NativeBabyBearLookupLogBudget (LookupFactorKeyBudget lookupFactorReadEligible lookupFactorReadScore
  lookup_factor_first_read_charge_le_budget) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (Input) in
open OracleProgram (bind) in
/-- Count attacker observations by interpreter work and verifier observations
by distinct native linear keys on the actual composed run. -/
theorem width_eight_first_zeros_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel verificationBudget : ℕ) (verify : State → Program A)
    (budget : ∀ world, LookupFactorKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1)
      world linearReadHeader verificationBudget)
    (event : ℕ → Set World)
    (charge :
      let program := bind (take code publicData fuel (initialise code privateData)) verify
      law (⋃ position, event position) ≤ ∫⁻ world, ∑' position : ℕ,
        lookupFactorReadScore linearReadHeader (1 / (2 : ENNReal)^216)
          (OracleProgram.runPrefix position program world).run ∂law) :
    law (⋃ position, event position) ≤ (1 / (2 : ENNReal)^216) *
      (ClosedByteMachineWork.expectedWork code publicData privateData + verificationBudget) := by
  let attacker := take code publicData fuel (initialise code privateData)
  let program := bind attacker verify
  let work := ClosedByteMachineWork.lifetimeWork code publicData privateData
  let rate : ENNReal := 1 / (2 : ENNReal)^216
  refine charge.trans ((lintegral_mono (g := fun world => rate * (work world + verificationBudget)) (fun world => ?_)).trans ?_)
  · have keys := LookupFactorKeyBudget.bind attacker verify world linearReadHeader
      (run attacker world).run.2.length verificationBudget
      (LookupFactorKeyBudget.log attacker world linearReadHeader) (budget world)
    refine (lookup_factor_first_read_charge_le_budget program world linearReadHeader rate _ keys).trans ?_
    have observations : ((run attacker world).run.2.length : ENNReal) ≤ work world :=
      (Nat.cast_le.mpr (ClosedByteMachineLogWork.log_le_work code publicData fuel
        (initialise code privateData) world)).trans
        (le_iSup (fun steps => ClosedByteMachineWork.prefixWork code publicData privateData steps world) fuel)
    simpa only [Nat.cast_add] using
      (mul_le_mul' (a := rate) le_rfl (add_le_add observations (le_refl (verificationBudget : ENNReal))))
  · have measured : Measurable work := ClosedByteMachineWork.lifetimeWork_measurable code publicData privateData
    have integrand : Measurable (fun world => work world + (verificationBudget : ENNReal)) :=
      measured.add measurable_const
    rw [lintegral_const_mul _ integrand,
      lintegral_add_left measured (fun _ => (verificationBudget : ENNReal)), lintegral_const]
    simp [work, rate, ClosedByteMachineWork.expectedWork]


open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables message) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open ClosedByteMachineBabyBearFieldWork (roleRate) in
open InputIndexedOracle (Input) in
open OracleProgram (bind) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearLookupTerminal (HelperOpeningFailure) in
/-- Expected-work bound for false acceptance by the executed BabyBear
linear verifier, restricted to the common safe histories. Both branches
use its actual sized sampler and opening-loop budgets. -/
theorem verifyLinear_false_acceptance_le_work
    (code : List Instruction) (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (parameters : BatchParameters) (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (fieldFuel openingFuel : ℕ) (dummy : NativeRootMessage.Digest)
    (profile : NativeRootMessage.Digest) (maximumRoots : ℕ) (enabled : State → Bool)
    (parent : State → Transcript) (roots : State → NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : ∀ state, LinearRelations (roots state).val.length)
    (values : ∀ state, Fin (roots state).val.length → Fin 8 → BabyBear)
    (responses : ∀ state, Fin (roots state).val.length → NativeBabyBearSingleOpening.Responses)
    (columns : ∀ state, Fin (roots state).val.length → List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 8)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (framed : ∀ state, NativeTranscriptFraming.Framed (parent state))
    (trusted : ∀ state, (parent state).profile = profile)
    (rootBound : ∀ state, (roots state).val.length ≤ maximumRoots)
    (bindingFits : ∀ state,
      (NativeBabyBearLinearMessage.codec.encode (linearBinding (roots state) (relations state))).length <
        TranscriptFrame.lengthLimit) :
    let count := left .babyBear role + (roleVariables .babyBear role - left .babyBear role)
    ∀ countFits : count < 2 ^ 64,
    (∀ state (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (i : Fin (roots state).val.length), enabled state = true →
      (NativeBabyBearSingleOpening.queryBytes ((roots state).val.get i).2 (linearRawQuery query countFits)
        (linearRawClaim (values state i))).length < TranscriptFrame.lengthLimit ∧
      (NativeBabyBearSingleOpening.responsesCodec.encode (responses state i)).length < TranscriptFrame.lengthLimit) →
    let attacker := take code publicData fuel (initialise code privateData)
    let chosen := fun world => (run attacker world).run.1
    let linear := fun state => verifyLinear parameters fieldFuel openingFuel count countFits (parent state) (roots state)
      (relations state) (values state) (responses state) (columns state)
    let verify := fun state => if enabled state then linear state else .pure none
    let program := bind attacker verify
    let sources := fun world => linearReferenceSources program world role isSource dummy (roots (chosen world)).val.get
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law {world | (∃ returned, (run program world).run.1 = some returned) ∧
      ¬ ProgramReceiptCoverage.Bad program world ∧ ¬ ProgramReceiptCollision.Bad program world ∧
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ¬ PackedLinear.Holds ((relations (chosen world)).val.map Subtype.val) (sources world)} ≤
      ((1 / (2 : ENNReal)^142) * work +
        (ClosedByteMachineBabyBearFieldWork.rate * work + (maximumRoots : ENNReal) * roleRate role) +
        ((1 / (2 : ENNReal)^141) + (1 / (2 : ENNReal)^141)) * (work + maximumRoots)) +
      (1 / (2 : ENNReal)^216) * (work + count) := by
  intro count countFits fits attacker chosen linear verify program sources work
  let rootSafe := fun world => CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy
    NativeMerkleShapeFamily.shape
    (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2
  let opened : Set World := {world | (∃ returned, (run program world).run.1 = some returned) ∧
    HelperOpeningFailure program world profile dummy}
  let stopped := fun position => {world | ¬ ProgramReceiptCollision.Bad program world ∧ rootSafe world ∧
    Nonempty (ReachedLinearStop program world position fieldFuel count (by decide)
      (bindLinearParent (parent (chosen world)) (linearBinding (roots (chosen world)) (relations (chosen world))))
      ((relations (chosen world)).val.map Subtype.val) (sources world))}
  have width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role := by
    rw [widthEq]
    rcases isSource with rfl | rfl <;> rfl
  have budgets (world : World) (gate : enabled (chosen world) = true) := verifyLinear_opening_budgets parameters role fieldFuel openingFuel count countFits
    (parent (chosen world)) world (roots (chosen world)) (relations (chosen world))
    (values (chosen world)) (responses (chosen world)) (columns (chosen world))
    built width quota (framed _) (bindingFits _) (fun query i => fits _ query i gate)
  have openingCharge := NativeBabyBearLookupRegistry.helper_mismatch_le_work code publicData privateData fuel verify
    profile dummy ((maximumRoots : ENNReal) * roleRate role) maximumRoots opened
    (fun world => by
      change ClosedByteMachineBabyBearFieldWork.OpeningKeyBudget profile (verify (chosen world)) world _
      dsimp only [verify]
      split
      · rename_i gate
        obtain ⟨keys, budget, covered⟩ := (budgets world gate).1
        rw [trusted] at covered budget
        have bound : ((roots (chosen world)).val.length : ENNReal) ≤ maximumRoots := by
          exact_mod_cast rootBound (chosen world)
        exact ⟨keys, budget.trans (mul_le_mul' bound le_rfl), covered⟩
      · exact ClosedByteMachineBabyBearFieldWork.OpeningKeyBudget.pure _ _ _ _)
    (fun world => by
      change NativeBabyBearSingleIndexCut.ColumnKeyBudget (verify (chosen world)) world _
      dsimp only [verify]
      split
      · rename_i gate
        obtain ⟨keys, budget, covered⟩ := (budgets world gate).2.1
        exact ⟨keys, budget.trans (rootBound _), covered⟩
      · exact NativeBabyBearSingleIndexCut.ColumnKeyBudget.pure _ _ _)
    (by
      intro world member
      dsimp only
      obtain ⟨⟨returned, accepted⟩, failure⟩ := member
      change (run (bind attacker verify) world).run.1 = some returned at accepted
      rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      change (run (verify (chosen world)) world).run.1 = some returned at accepted
      change NativeBabyBearSingleIndexCut.FieldBeforeIndex profile (run (verify (chosen world)) world).run.2 ∧ _
      by_cases gate : enabled (chosen world) = true
      · simp only [verify, gate, ite_true] at accepted ⊢
        have before := (budgets world gate).2.2 returned accepted
        rw [trusted] at before
        exact ⟨before, failure⟩
      · simp only [verify, gate] at accepted
        change none = some returned at accepted
        contradiction)
  have stopCharge := width_eight_first_zeros_le_work code publicData privateData fuel count verify
    (fun world => by
      change NativeBabyBearLookupLogBudget.LookupFactorKeyBudget (verify (chosen world)) world linearReadHeader count
      dsimp only [verify]
      split
      · rename_i gate
        exact verifyLinear_coefficient_key_budget parameters fieldFuel openingFuel count countFits
          (parent (chosen world)) world (roots (chosen world)) (relations (chosen world))
          (values (chosen world)) (responses (chosen world)) (columns (chosen world))
          (framed _) (bindingFits _) (fun query i => fits _ query i gate)
      · exact NativeBabyBearLookupLogBudget.LookupFactorKeyBudget.pure _ _ _ _) stopped
    (adaptiveLinearRelationsStops_le_charge program dummy fieldFuel (by decide) role isSource
      (fun world => parent (chosen world)) (fun world => roots (chosen world)) (fun _ => framed _)
      (fun world other => (trusted (chosen world)).trans (trusted (chosen other)).symm)
      (fun world => relations (chosen world)) (fun _ => bindingFits _) stopped
      (fun _ _ hit => hit.2.2) (fun _ _ hit => hit.1) (fun _ _ hit => hit.2.1))
  refine ((measure_mono (t := opened ∪ ⋃ position, stopped position) ?_).trans (measure_union_le _ _)).trans
    (add_le_add openingCharge stopCharge)
  intro world member
  obtain ⟨⟨returned, accepted⟩, receiptSafe, collisionSafe, safe, wrong⟩ := member
  have execution := accepted
  change (run (bind attacker verify) world).run.1 = some returned at execution
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at execution
  change (run (verify (chosen world)) world).run.1 = some returned at execution
  have gate : enabled (chosen world) = true := by
    by_contra disabled
    simp only [verify, disabled] at execution
    change none = some returned at execution
    contradiction
  have selected : verify (chosen world) = linear (chosen world) := by simp [verify, gate]
  have included : (run (linear (chosen world)) world).run.2.Sublist (run program world).run.2 := by
    rw [← selected]
    change (run (verify (run attacker world).run.1) world).run.2.Sublist (run (bind attacker verify) world).run.2
    rw [OracleProgram.run_bind, ObservationReplay.run_bind]
    exact List.sublist_append_right _ _
  rw [selected] at execution
  rcases verifyLinear_failure program world parameters role isSource fieldFuel openingFuel dummy
    (parent (chosen world)) returned (roots (chosen world)) (relations (chosen world))
    (values (chosen world)) (responses (chosen world)) (columns (chosen world)) built widthEq leftEq blocksEq
    power quota (framed _) (bindingFits _) countFits execution included (fun query i => fits _ query i gate) receiptSafe safe wrong
    with opening | ⟨position, stop⟩
  · rw [trusted] at opening
    exact Or.inl ⟨⟨returned, accepted⟩, opening⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨position, collisionSafe, safe, stop⟩)


open NativeBrakedownCalibration (Role) in
open ClosedByteMachineBabyBearFieldWork (roleRate rate) in
/-- The safe linear verifier fits a work allowance of 2⁻¹³⁶ for the source-role factor and variable budgets. -/
theorem verifyLinear_work_allowance (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (work : ENNReal) (factors count : ℕ)
    (startup : 4 ≤ work) (factorCap : factors ≤ 16) (variableCap : count ≤ 18) :
    ((1 / (2 : ENNReal)^142) * work + (rate * work + (factors : ENNReal) * roleRate role) +
      ((1 / (2 : ENNReal)^141) + (1 / (2 : ENNReal)^141)) * (work + factors)) +
    (1 / (2 : ENNReal)^216) * (work + count) ≤ (1 / (2 : ENNReal)^136) * work := by
  have roleCap : roleRate role ≤ 1 / (2 : ENNReal)^199 := by
    rcases isSource with rfl | rfl
    · exact le_rfl
    · unfold roleRate NativeBabyBearBatchRandomLaw.proximityBits
      exact ENNReal.div_le_div le_rfl (pow_le_pow_right₀ (by norm_num) (by decide : 199 ≤ 207))
  have factorCost : (factors : ENNReal) ≤ 4 * work := calc
    _ ≤ (16 : ENNReal) := by exact_mod_cast factorCap
    _ = 4 * 4 := by norm_num
    _ ≤ _ := mul_le_mul' le_rfl startup
  have variableCost : (count : ENNReal) ≤ 8 * work := calc
    _ ≤ (18 : ENNReal) := by exact_mod_cast variableCap
    _ ≤ 8 * 4 := by norm_num
    _ ≤ _ := mul_le_mul' le_rfl startup
  have coefficientNN : (1 / (2 : NNReal)^142) + (1 / 2^137 + 4 * (1 / 2^199)) +
      ((1 / 2^141) + (1 / 2^141)) * (1 + 4) + (1 / 2^216) * (1 + 8) ≤ 1 / 2^136 := by
    apply NNReal.coe_le_coe.mp
    push_cast
    norm_num
  have coefficient : (1 / (2 : ENNReal)^142) + (1 / 2^137 + 4 * (1 / 2^199)) +
      ((1 / 2^141) + (1 / 2^141)) * (1 + 4) + (1 / 2^216) * (1 + 8) ≤ 1 / 2^136 := by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
      ENNReal.coe_div (by positivity : (2 : NNReal)^142 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^137 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^199 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^141 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^216 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^136 ≠ 0)] using ENNReal.coe_le_coe.mpr coefficientNN
  refine (add_le_add (add_le_add (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' factorCost roleCap)))
    (mul_le_mul' le_rfl (add_le_add le_rfl factorCost))) (mul_le_mul' le_rfl (add_le_add le_rfl variableCost))).trans ?_
  calc
    _ = ((1 / (2 : ENNReal)^142) + (1 / 2^137 + 4 * (1 / 2^199)) +
      ((1 / 2^141) + (1 / 2^141)) * (1 + 4) + (1 / 2^216) * (1 + 8)) * work := by
      unfold rate
      ring
    _ ≤ _ := mul_le_mul' coefficient le_rfl


/-- The characteristic-division loop used by the native radix verifier. -/
def canonicalRadixDigitCount (bits : ℕ) (positive : 0 < bits) : ℕ :=
  NativeGoldPbsDigits.loop (2 ^ bits)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ bits))
    (babyBearModulus - 1)

/-- A linear radix binding has the source, the digits, and one more borrow
than digit. Both calibrated radix widths fit the opening budget. -/
theorem canonicalRadixLinearRoots_le (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8)
    (positive : 0 < bits) : 2 * canonicalRadixDigitCount bits positive + 2 ≤ 16 := by
  have large : canonicalRadixDigitCount bits positive ≤ 7 := by
    unfold canonicalRadixDigitCount
    apply NativeGoldPbsDigits.loop_bound
    rcases calibrated with rfl | rfl <;> decide +kernel
  omega

open NativeCanonicalLookupWire (Source) in
/-- The native verifier's source, supplied digits, and supplied borrow roots,
with both list counts checked before they enter the linear binding. -/
structure CanonicalRadixLayout (digits : ℕ) where
  source : Source
  digitRoots : List Source
  borrowRoots : List Source
  digitCount : digitRoots.length = digits
  borrowCount : borrowRoots.length = digits + 1

open NativeCanonicalLookupWire (Source) in
def CanonicalRadixLayout.checked (digits : ℕ) (source : Source) (digitRoots borrowRoots : List Source) :
    Option (CanonicalRadixLayout digits) :=
  if digitCount : digitRoots.length = digits then
    if borrowCount : borrowRoots.length = digits + 1 then
      some ⟨source, digitRoots, borrowRoots, digitCount, borrowCount⟩
    else none
  else none

open NativeCanonicalLookupWire (Source) in
/-- A well-typed layout for the inactive branch of the count check. -/
def CanonicalRadixLayout.inactive (digits : ℕ) (source : Source) : CanonicalRadixLayout digits :=
  ⟨source, List.replicate digits source, List.replicate (digits + 1) source,
    List.length_replicate, List.length_replicate⟩

open NativeCanonicalLookupWire (Source) in
def CanonicalRadixLayout.roots {digits : ℕ} (layout : CanonicalRadixLayout digits) (small : digits ≤ 7) :
    NativePrefixCodec.Vector Source :=
  ⟨layout.source :: (layout.digitRoots ++ layout.borrowRoots), by
    rw [List.length_cons, List.length_append, layout.digitCount, layout.borrowCount]
    have capacity : (16 : ℕ) < 2 ^ 64 := by decide
    omega⟩

theorem CanonicalRadixLayout.roots_length {digits : ℕ} (layout : CanonicalRadixLayout digits)
    (small : digits ≤ 7) : (layout.roots small).val.length = 2 * digits + 2 := by
  change (layout.source :: (layout.digitRoots ++ layout.borrowRoots)).length = _
  rw [List.length_cons, List.length_append, layout.digitCount, layout.borrowCount]
  omega

def radixRelationPacket (digits : ℕ) (small : digits ≤ 7) (radix : BabyBear) :
    LinearRelations (2 * digits + 2) :=
  ⟨[⟨DecompositionLinear.reconstruction radix, by
      simp only [DecompositionLinear.reconstruction, List.length_cons, List.length_ofFn]
      have capacity : (8 : ℕ) < 2 ^ 64 := by decide
      omega⟩,
    ⟨[(1, DecompositionLinear.firstBorrow)], by change (1 : ℕ) < 2 ^ 64; decide⟩,
    ⟨[(1, DecompositionLinear.lastBorrow)], by change (1 : ℕ) < 2 ^ 64; decide⟩],
    by change (3 : ℕ) < 2 ^ 64; decide⟩

private theorem radixRelationPacket_values (digits : ℕ) (small : digits ≤ 7) (radix : BabyBear) :
    (radixRelationPacket digits small radix).val.map Subtype.val = DecompositionLinear.relations (d := digits) radix :=
  rfl

/-- Use the trusted radix powers and zero-borrow endpoint constraints in
the very same source order that is serialized in the linear binding. -/
def CanonicalRadixLayout.relations {digits : ℕ} (layout : CanonicalRadixLayout digits)
    (small : digits ≤ 7) (radix : BabyBear) : LinearRelations (layout.roots small).val.length :=
  cast (congrArg LinearRelations (layout.roots_length small).symm) (radixRelationPacket digits small radix)

theorem CanonicalRadixLayout.relations_values {digits : ℕ} (layout : CanonicalRadixLayout digits)
    (small : digits ≤ 7) (radix : BabyBear) :
    HEq ((layout.relations small radix).val.map Subtype.val) (DecompositionLinear.relations (d := digits) radix) := by
  have transported (size : ℕ) (length : 2 * digits + 2 = size) :
      HEq ((cast (congrArg LinearRelations length) (radixRelationPacket digits small radix)).val.map Subtype.val)
        (DecompositionLinear.relations (d := digits) radix) := by
    cases length
    exact heq_of_eq (radixRelationPacket_values digits small radix)
  exact transported _ (layout.roots_length small).symm

/-- Relabeling the source slots by the assembled list length preserves the
linear failure predicate that the verifier charges. -/
theorem CanonicalRadixLayout.holds_iff {digits n : ℕ} (layout : CanonicalRadixLayout digits)
    (small : digits ≤ 7) (radix : BabyBear)
    (tables : Fin (2 * digits + 2) → MatrixFold.Cube n → Fin 8 → BabyBear) :
    PackedLinear.Holds ((layout.relations small radix).val.map Subtype.val)
      (tables ∘ Fin.cast (layout.roots_length small)) ↔
    PackedLinear.Holds (DecompositionLinear.relations radix) tables := by
  have aligned (size : ℕ) (length : size = 2 * digits + 2) :
      PackedLinear.Holds
        ((cast (congrArg LinearRelations length.symm) (radixRelationPacket digits small radix)).val.map Subtype.val)
        (tables ∘ Fin.cast length) ↔ PackedLinear.Holds (DecompositionLinear.relations radix) tables := by
    cases length
    change PackedLinear.Holds ((radixRelationPacket digits small radix).val.map Subtype.val) tables ↔ _
    rw [radixRelationPacket_values]
  exact aligned _ (layout.roots_length small)

open NativeBrakedownCalibration (Role) in
/-- The two linear predicates use the same reference words when their key
enumerations agree, including repeated commitment keys. -/
theorem CanonicalRadixLayout.reference_holds_iff {A : Type} (program : Program A) (world : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource) (dummy : NativeRootMessage.Digest)
    {digits : ℕ} (layout : CanonicalRadixLayout digits) (small : digits ≤ 7) (radix : BabyBear)
    (keys : Fin (2 * digits + 2) → NativeCanonicalLookupWire.Source)
    (ordered : List.ofFn keys = (layout.roots small).val) :
    PackedLinear.Holds ((layout.relations small radix).val.map Subtype.val)
      (linearReferenceSources program world role isSource dummy (layout.roots small).val.get) ↔
    PackedLinear.Holds (DecompositionLinear.relations radix)
      (linearReferenceSources program world role isSource dummy keys) := by
  let tables := linearReferenceSources program world role isSource dummy keys
  have keyEq : (layout.roots small).val.get = keys ∘ Fin.cast (layout.roots_length small) := by
    apply List.ofFn_injective
    rw [List.ofFn_get]
    exact ordered.symm.trans (List.ofFn_congr (layout.roots_length small).symm keys)
  rw [keyEq]
  exact layout.holds_iff small radix tables

open NativeTranscript (Transcript) in
open NativeCanonicalLookupWire (Source) in
open NativeBabyBearColumnChecks (BatchParameters) in
/-- Run the calibrated linear stage after the native radix list-count checks.
All claim and opening slots use the assembled source/digit/borrow order. -/
def verifyCanonicalRadixLinear (parameters : BatchParameters) (fieldFuel openingFuel count : ℕ)
    (countFits : count < 2 ^ 64) (parent : Transcript) (bits : ℕ)
    (calibrated : bits = 5 ∨ bits = 8) (positive : 0 < bits)
    (source : Source) (digitRoots borrowRoots : List Source)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → NativeBabyBearSingleOpening.Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) → List NativeBabyBearColumnAuthentication.Column) :
    Program (Option Transcript) :=
  let checked := CanonicalRadixLayout.checked (canonicalRadixDigitCount bits positive) source digitRoots borrowRoots
  if checked.isSome then
    let layout := checked.getD (CanonicalRadixLayout.inactive (canonicalRadixDigitCount bits positive) source)
    have small : canonicalRadixDigitCount bits positive ≤ 7 := by
      have cap := canonicalRadixLinearRoots_le bits calibrated positive
      omega
    let slot := Fin.cast (layout.roots_length small)
    verifyLinear parameters fieldFuel openingFuel count countFits parent (layout.roots small)
      (layout.relations small (2 ^ bits)) (values ∘ slot) (responses ∘ slot) (columns ∘ slot)
  else .pure none

open NativeTranscript (Transcript) in
open NativeCanonicalLookupWire (Source) in
open NativeBabyBearColumnChecks (BatchParameters) in
theorem verifyCanonicalRadixLinear_of_counts (parameters : BatchParameters)
    (fieldFuel openingFuel count : ℕ) (countFits : count < 2 ^ 64) (parent : Transcript)
    (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8) (positive : 0 < bits)
    (source : Source) (digitRoots borrowRoots : List Source)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → NativeBabyBearSingleOpening.Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) → List NativeBabyBearColumnAuthentication.Column)
    (digits : digitRoots.length = canonicalRadixDigitCount bits positive)
    (borrows : borrowRoots.length = canonicalRadixDigitCount bits positive + 1)
    (small : canonicalRadixDigitCount bits positive ≤ 7) :
    let layout : CanonicalRadixLayout (canonicalRadixDigitCount bits positive) :=
      ⟨source, digitRoots, borrowRoots, digits, borrows⟩
    let slot := Fin.cast (layout.roots_length small)
    verifyCanonicalRadixLinear parameters fieldFuel openingFuel count countFits
      parent bits calibrated positive source digitRoots borrowRoots values responses columns =
    verifyLinear parameters fieldFuel openingFuel count countFits parent (layout.roots small)
      (layout.relations small (2 ^ bits)) (values ∘ slot) (responses ∘ slot) (columns ∘ slot) := by
  have checked : CanonicalRadixLayout.checked (canonicalRadixDigitCount bits positive)
      source digitRoots borrowRoots = some ⟨source, digitRoots, borrowRoots, digits, borrows⟩ := by
    simp only [CanonicalRadixLayout.checked, dite_eq_left digits, dite_eq_left borrows]
  let execute (result : Option (CanonicalRadixLayout (canonicalRadixDigitCount bits positive))) :
      Program (Option Transcript) :=
    if result.isSome then
      let layout := result.getD (CanonicalRadixLayout.inactive (canonicalRadixDigitCount bits positive) source)
      let slot := Fin.cast (layout.roots_length small)
      verifyLinear parameters fieldFuel openingFuel count countFits parent (layout.roots small)
        (layout.relations small (2 ^ bits)) (values ∘ slot) (responses ∘ slot) (columns ∘ slot)
    else .pure none
  change execute (CanonicalRadixLayout.checked (canonicalRadixDigitCount bits positive) source digitRoots borrowRoots) = _
  rw [checked]
  rfl

open NativeTranscript (Transcript) in
open NativeCanonicalLookupWire (Source) in
open NativeBabyBearColumnChecks (BatchParameters) in
theorem verifyCanonicalRadixLinear_accepted_counts (parameters : BatchParameters)
    (fieldFuel openingFuel count : ℕ) (countFits : count < 2 ^ 64) (parent returned : Transcript)
    (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8) (positive : 0 < bits)
    (source : Source) (digitRoots borrowRoots : List Source)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → NativeBabyBearSingleOpening.Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) → List NativeBabyBearColumnAuthentication.Column)
    (world : World)
    (accepted : (run (verifyCanonicalRadixLinear parameters fieldFuel openingFuel count countFits
      parent bits calibrated positive source digitRoots borrowRoots values responses columns) world).run.1 =
      some returned) :
    digitRoots.length = canonicalRadixDigitCount bits positive ∧
    borrowRoots.length = canonicalRadixDigitCount bits positive + 1 := by
  unfold verifyCanonicalRadixLinear CanonicalRadixLayout.checked at accepted
  by_cases digits : digitRoots.length = canonicalRadixDigitCount bits positive
  · by_cases borrows : borrowRoots.length = canonicalRadixDigitCount bits positive + 1
    · exact ⟨digits, borrows⟩
    · simp only [dite_eq_left digits, dite_eq_right borrows] at accepted
      change none = some returned at accepted
      contradiction
  · simp only [dite_eq_right digits] at accepted
    change none = some returned at accepted
    contradiction

open NativeBrakedownCalibration (Role left roleVariables) in
theorem calibratedLinearCount_le (role : Role) (isSource : role = .source ∨ role = .finalSource) :
    left .babyBear role + (roleVariables .babyBear role - left .babyBear role) ≤ 18 := by
  rcases isSource with rfl | rfl <;> decide +kernel

open NativeTranscript (Transcript) in
open NativeBrakedownCalibration (Role left roleVariables message) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open ClosedByteMachineBabyBearFieldWork (roleRate) in
open InputIndexedOracle (Input) in
open OracleProgram (bind) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearLookupTerminal (HelperOpeningFailure) in
/-- The calibrated BabyBear canonical radix linear stage fits a 2⁻¹³⁶
expected-work allowance on the common safe histories. -/
theorem verifyCanonicalRadixLinear_false_acceptance_le_work
    (code : List Instruction) (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (parameters : BatchParameters) (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (fieldFuel openingFuel : ℕ) (dummy : NativeRootMessage.Digest)
    (profile : NativeRootMessage.Digest) (bits : ℕ)
    (calibrated : bits = 5 ∨ bits = 8) (positive : 0 < bits)
    (parent : State → Transcript) (source : State → NativeCanonicalLookupWire.Source)
    (digitRoots borrowRoots : State → List NativeCanonicalLookupWire.Source)
    (values : State → Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : State → Fin (2 * canonicalRadixDigitCount bits positive + 2) → NativeBabyBearSingleOpening.Responses)
    (columns : State → Fin (2 * canonicalRadixDigitCount bits positive + 2) →
      List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 8)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (framed : ∀ state, NativeTranscriptFraming.Framed (parent state))
    (trusted : ∀ state, (parent state).profile = profile) :
    have small : canonicalRadixDigitCount bits positive ≤ 7 := by
      have cap := canonicalRadixLinearRoots_le bits calibrated positive
      omega
    let checked := fun state => CanonicalRadixLayout.checked (canonicalRadixDigitCount bits positive)
      (source state) (digitRoots state) (borrowRoots state)
    let layout := fun state => (checked state).getD
      (CanonicalRadixLayout.inactive (canonicalRadixDigitCount bits positive) (source state))
    let roots := fun state => (layout state).roots small
    let relations := fun state => (layout state).relations small (2 ^ bits)
    let slot := fun state => Fin.cast ((layout state).roots_length small)
    (∀ state,
      (NativeBabyBearLinearMessage.codec.encode (linearBinding (roots state) (relations state))).length <
        TranscriptFrame.lengthLimit) →
    let count := left .babyBear role + (roleVariables .babyBear role - left .babyBear role)
    ∀ countFits : count < 2 ^ 64,
    (∀ state (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (i : Fin (roots state).val.length), (checked state).isSome = true →
      (NativeBabyBearSingleOpening.queryBytes ((roots state).val.get i).2 (linearRawQuery query countFits)
        (linearRawClaim (values state (slot state i)))).length < TranscriptFrame.lengthLimit ∧
      (NativeBabyBearSingleOpening.responsesCodec.encode (responses state (slot state i))).length < TranscriptFrame.lengthLimit) →
    let attacker := take code publicData fuel (initialise code privateData)
    let chosen := fun world => (run attacker world).run.1
    let verify := fun state => verifyCanonicalRadixLinear parameters fieldFuel openingFuel count countFits
      (parent state) bits calibrated positive (source state) (digitRoots state) (borrowRoots state)
      (values state) (responses state) (columns state)
    let program := bind attacker verify
    let sources := fun world => linearReferenceSources program world role isSource dummy (roots (chosen world)).val.get
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law {world | (∃ returned, (run program world).run.1 = some returned) ∧
      ¬ ProgramReceiptCoverage.Bad program world ∧ ¬ ProgramReceiptCollision.Bad program world ∧
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ¬ PackedLinear.Holds ((relations (chosen world)).val.map Subtype.val) (sources world)} ≤
      (1 / (2 : ENNReal)^136) * work := by
  intro small checked layout roots relations slot bindingFits count countFits fits
  have rootBound (state : State) : (roots state).val.length ≤ 16 := by
    change ((layout state).roots small).val.length ≤ 16
    rw [CanonicalRadixLayout.roots_length]
    exact canonicalRadixLinearRoots_le bits calibrated positive
  have charged := verifyLinear_false_acceptance_le_work code publicData privateData fuel
    parameters role isSource fieldFuel openingFuel dummy profile 16 (fun state => (checked state).isSome) parent roots relations
    (fun state => values state ∘ slot state) (fun state => responses state ∘ slot state)
    (fun state => columns state ∘ slot state) built widthEq leftEq blocksEq power quota framed trusted rootBound bindingFits countFits fits
  exact charged.trans (verifyLinear_work_allowance role isSource _ 16 count
    (ClosedByteMachineWork.four_le_expectedWork code publicData privateData) le_rfl
    (calibratedLinearCount_le role isSource))



end

end FormalProof4FHE.HasteBoots.NativeBabyBearLinearRisk
