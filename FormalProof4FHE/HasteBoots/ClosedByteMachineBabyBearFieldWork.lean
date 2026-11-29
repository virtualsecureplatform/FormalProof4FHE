module

public import FormalProof4FHE.HasteBoots.ClosedByteMachineBabyBearReceiptWork
public import FormalProof4FHE.HasteBoots.ProgramObservationClock
public import FormalProof4FHE.HasteBoots.NativeBabyBearSingleOpening
public import FormalProof4FHE.HasteBoots.NativeGoldPbsDigits
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.ClosedByteMachineBabyBearFieldWork

open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open NativeTranscript (Execution Observation)
open OracleProgram (run)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp

noncomputable section

structure View where
  geometry : NativeBrakedownParameters.Geometry
  role : NativeBrakedownCalibration.Role
  height : geometry.height = NativeBrakedownCalibration.height .babyBear role
  supported : geometry.height ≤ 26
  positiveBlock : NeZero geometry.blockWidth
  parent : NativeTranscript.Transcript
  root : Digest
  log : MerkleTreeExtractor.QueryLog Input Digest
  label : Input

def View.fieldPhase (v : View) : NativeTranscript.FieldPhase :=
  NativePrimeRequest.phase NativeFields.babyBearModulus v.parent .vector v.label v.geometry.randomCount

def View.width (v : View) := NativeBrakedownCalibration.testWidth .babyBear v.role
def View.coefficients (v : View) := NativeBrakedownCalibration.message .babyBear v.role
def View.radius (v : View) := NativeBrakedownCalibration.radius .babyBear v.role
def View.code (v : View) :=
  BlockCode.code (NTTButterfly.domain v.geometry.height (NativeNTTRoots.babyBearRoot v.geometry.height)
    (NativeNTTRoots.babyBearRoot_primitive v.geometry.height v.supported)) v.coefficients v.geometry.blockWidth

def View.far (dummy : Digest) (v : View) : Prop :=
  ¬ ∃ source, CommonSource.RowsIn v.code source ∧
    hammingDist (NativeBabyBearColumnChecks.snapshotWord v.geometry dummy v.root v.log) source ≤ v.radius

def View.matrixClose (dummy : Digest) (v : View) (matrix : Fin v.width → Fin v.geometry.rows → NativeFields.BabyBear) : Prop :=
  ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane)
    (NativeBabyBearColumnChecks.snapshotWord v.geometry dummy v.root v.log))
      (v.code : Set (Fin (2^v.geometry.height) → Fin v.geometry.blockWidth → NativeFields.BabyBear)) ≤ v.radius

def View.proximity (dummy : Digest) (v : View) (world : World) : Prop :=
  ∃ fuel, (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel v.width v.geometry.rows
    v.fieldPhase world).elim False (v.matrixClose dummy)

theorem View.proximity_measurable (dummy : Digest) (v : View) :
    MeasurableSet {world | v.proximity dummy world} := by
  have union : {world | v.proximity dummy world} = ⋃ fuel : ℕ, {world |
    (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel v.width v.geometry.rows
      v.fieldPhase world).elim False (v.matrixClose dummy)} := by
    ext world
    simp [View.proximity]
  rw [union]
  apply MeasurableSet.iUnion
  intro fuel
  let mod := NativeFields.babyBearModulus
  let count := v.geometry.rows * v.width
  let collector := NativeFieldVector.collect mod fuel (NativeFieldVector.initial v.fieldPhase count)
  simpa only [collector, NativeFieldMatrixLaw.values, NativeFieldVectorLaw.values, NativeFieldVector.run_collect] using
    OracleExecutionLaw.event_measurable (OracleProgram.run_replay collector)
      (fun result => ((NativeFieldVectorValues.project mod count 0 result.1).map
        (NativeFieldMatrixLaw.reshape mod v.width v.geometry.rows)).elim False (v.matrixClose dummy))

abbrev Packet (S A : Type) := (S ⊕ A) × List Observation

def selected {S A : Type} (step : S → OracleMachine.Command S A) (candidate : Packet S A → Option View)
    (packet : Packet S A) : Option View := do
  let key ← CausalStreamExposure.firstRead step packet
  let view ← candidate packet
  if key = view.fieldPhase.pending.input then some view else none

/-- The trusted geometry and framed request identify the root. The
checkpoint is recovered from the observed packet using that identity. -/
structure Request where
  geometry : NativeBrakedownParameters.Geometry
  role : NativeBrakedownCalibration.Role
  height : geometry.height = NativeBrakedownCalibration.height .babyBear role
  supported : geometry.height ≤ 26
  positiveBlock : NeZero geometry.blockWidth
  parent : NativeTranscript.Transcript
  context : Digest
  root : Digest
  label : Input

def Request.key (request : Request) : Input :=
  (NativePrimeRequest.phase NativeFields.babyBearModulus request.parent .vector request.label
    request.geometry.randomCount).pending.input

/-- Decode the root and parent of the field request from its frames.
The calibrated geometry and transcript profile are trusted inputs. -/
def decodeFieldRequest (g : NativeBrakedownParameters.Geometry) (role : NativeBrakedownCalibration.Role)
    (height : g.height = NativeBrakedownCalibration.height .babyBear role)
    (supported : g.height ≤ 26) (positiveBlock : NeZero g.blockWidth)
    (profile : Digest) (input : Input) : Option Request := do
  let frames ← TranscriptFrame.decodeAll input
  let reversedParent := frames.reverse.drop 3
  let batch ← reversedParent.head?
  match NativeRootInputView.frameSources batch with
  | some [(context, root)] =>
    let parent : NativeTranscript.Transcript := ⟨TranscriptFrame.encodeMany reversedParent.reverse, profile⟩
    let request : Request := ⟨g, role, height, supported, positiveBlock, parent, context, root, NativeTranscript.utf8 "mw batch random linear test"⟩
    if request.key = input then some request else none
  | _ => none

theorem decodeFieldRequest_native (g : NativeBrakedownParameters.Geometry) (role : NativeBrakedownCalibration.Role)
    (height : g.height = NativeBrakedownCalibration.height .babyBear role)
    (supported : g.height ≤ 26) (positiveBlock : NeZero g.blockWidth)
    (context root : Digest) (queries : NativeBabyBearColumnChecks.BatchQueries)
    (claims : NativeBabyBearColumnChecks.BatchClaims) (parent : NativeTranscript.Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ entry ∈ before ++ NativeBabyBearBatchRoot.frame context root queries claims ::
      NativeBabyBearBatchRoot.randomFrames g, TranscriptFrame.Valid entry) :
    let request : Request := ⟨g, role, height, supported, positiveBlock,
      NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims, context, root, NativeTranscript.utf8 "mw batch random linear test"⟩
    decodeFieldRequest g role height supported positiveBlock parent.profile request.key = some request := by
  intro request
  let batch := NativeBabyBearBatchRoot.frame context root queries claims
  let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
  let frames := before ++ batch :: NativeBabyBearBatchRoot.randomFrames g
  have fieldKey : request.key = TranscriptFrame.encodeMany frames :=
    NativeBabyBearBatchRoot.random_input g context root queries claims parent before encoded
  have strip : frames.reverse.drop 3 = batch :: before.reverse := by
    simp [frames, NativeBabyBearBatchRoot.randomFrames, List.reverse_append]
  have restored : (⟨TranscriptFrame.encodeMany (batch :: before.reverse).reverse, parent.profile⟩ :
      NativeTranscript.Transcript) = bound := by
    have reverse : (batch :: before.reverse).reverse = before ++ [batch] := by simp
    have single : TranscriptFrame.encodeMany [batch] = TranscriptFrame.encode batch := by
      simp [TranscriptFrame.encodeMany]
    rw [reverse, SingleOpeningExposure.encodeMany_append, single]
    rw [← encoded]
    rfl
  have decoded := TranscriptFrame.decodeAll_encodeMany frames valid
  have source := NativeBabyBearBatchRoot.frame_sources context root queries claims
  change NativeRootInputView.frameSources batch = _ at source
  unfold decodeFieldRequest
  rw [fieldKey, decoded]
  simp only [Option.bind_eq_bind, Option.bind_some, strip, List.head?_cons, source, restored]
  have keyEq : (Request.key ⟨g, role, height, supported, positiveBlock, bound, context, root, NativeTranscript.utf8 "mw batch random linear test"⟩) =
      TranscriptFrame.encodeMany frames := fieldKey
  rw [ite_eq_left keyEq]

open NativeBrakedownCalibration (Role roleVariables testWidth left domain codeWidth)

/-- Geometry used by the four calibrated BabyBear verifier roles. -/
def roleGeometry (role : Role) : NativeBrakedownParameters.Geometry :=
  let columns := 2^(roleVariables .babyBear role - left .babyBear role)
  let blocks := domain .babyBear role
  let block := codeWidth .babyBear
  let width := testWidth .babyBear role
  let rows := 2^left .babyBear role * width
  ⟨columns, blocks, block, rows, blocks * block, rows * block, width * columns,
    NativeBrakedownParameters.height blocks, ⟨rows * width, by cases role <;> decide +kernel⟩⟩

theorem roleGeometry_height (role : Role) :
    (roleGeometry role).height = NativeBrakedownCalibration.height .babyBear role := by
  cases role <;> decide +kernel

theorem roleGeometry_supported (role : Role) : (roleGeometry role).height ≤ 26 := by
  cases role <;> decide +kernel

theorem roleGeometry_positiveBlock (role : Role) : NeZero (roleGeometry role).blockWidth :=
  ⟨by change 8 ≠ 0; decide⟩

/-- A verifier geometry from the checked constructor agrees with the
calibration when its role dimensions and native code block layout agree. -/
theorem roleGeometry_of_build (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (g : NativeBrakedownParameters.Geometry) (role : Role)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g)
    (width : parameters.width.val = testWidth .babyBear role)
    (vars : parameters.numVariables.val = roleVariables .babyBear role)
    (leftVars : parameters.leftVariables.val = left .babyBear role)
    (blocks : parameters.code.blocks.val = domain .babyBear role)
    (blockWidth : parameters.code.blockWidth.val = codeWidth .babyBear) :
    g = roleGeometry role := by
  rw [(NativeBrakedownParameters.build_spec NativeGoldBlockCode.description parameters g built).computed]
  simp only [NativeBrakedownParameters.geometry, roleGeometry, width, vars, leftVars]
  change NativeBrakedownParameters.Geometry.mk _ parameters.code.blocks.val parameters.code.blockWidth.val
    _ _ _ _ _ _ = _
  simp only [NativeGoldBlockCode.description, blocks, blockWidth]

def roleForCount (count : NativeUsizeMessage.Usize) : Option Role :=
  if count.val = (roleGeometry .source).randomCount.val then some .source
  else if count.val = (roleGeometry .helper).randomCount.val then some .helper
  else if count.val = (roleGeometry .finalSource).randomCount.val then some .finalSource
  else if count.val = (roleGeometry .finalHelper).randomCount.val then some .finalHelper
  else none

theorem roleForCount_geometry (role : Role) : roleForCount (roleGeometry role).randomCount = some role := by
  cases role <;> decide +kernel

/-- The field count uniquely selects the calibrated geometry, and the
fixed-role decoder checks the complete pending key. -/
def decodeCalibratedFieldRequest (profile : Digest) (input : Input) : Option Request := do
  let frames ← TranscriptFrame.decodeAll input
  let field ← frames.reverse.head?
  let count ← NativeIndexInputView.readU64 (field.message.drop 16)
  let role ← roleForCount count
  decodeFieldRequest (roleGeometry role) role (roleGeometry_height role)
    (roleGeometry_supported role) (roleGeometry_positiveBlock role) profile input

theorem decodeCalibratedFieldRequest_receipt (profile : Digest) (consumed : Input) :
    decodeCalibratedFieldRequest profile (NativeReceiptPrefixView.key consumed) = none := by
  have rejected : TranscriptFrame.decodeAll (NativeReceiptPrefixView.key consumed) = none :=
    NativeTranscript.receipt_decode_rejected consumed
  simp [decodeCalibratedFieldRequest, rejected]

/-- Fixed-width index requests have no field count at offset sixteen. -/
theorem decodeCalibratedFieldRequest_short_last (profile : Digest)
    (frames : List TranscriptFrame.Frame) (last : TranscriptFrame.Frame)
    (valid : ∀ entry ∈ frames ++ [last], TranscriptFrame.Valid entry)
    (short : last.message.length ≤ 16) :
    decodeCalibratedFieldRequest profile (TranscriptFrame.encodeMany (frames ++ [last])) = none := by
  have dropped : last.message.drop 16 = [] := List.drop_eq_nil_of_le short
  have lastFrame : (frames ++ [last]).reverse.head? = some last := by simp [List.reverse_append]
  simp only [decodeCalibratedFieldRequest, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_eq_bind,
    Option.bind_some, lastFrame, dropped]
  rfl

theorem decodeCalibratedFieldRequest_native (role : Role)
    (context root : Digest) (queries : NativeBabyBearColumnChecks.BatchQueries)
    (claims : NativeBabyBearColumnChecks.BatchClaims) (parent : NativeTranscript.Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ entry ∈ before ++ NativeBabyBearBatchRoot.frame context root queries claims ::
      NativeBabyBearBatchRoot.randomFrames (roleGeometry role), TranscriptFrame.Valid entry) :
    let request : Request := ⟨roleGeometry role, role, roleGeometry_height role, roleGeometry_supported role,
      roleGeometry_positiveBlock role, NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims,
      context, root, NativeTranscript.utf8 "mw batch random linear test"⟩
    decodeCalibratedFieldRequest parent.profile request.key = some request := by
  intro request
  let g := roleGeometry role
  let frames := before ++ NativeBabyBearBatchRoot.frame context root queries claims :: NativeBabyBearBatchRoot.randomFrames g
  have keyEq : request.key = TranscriptFrame.encodeMany frames :=
    NativeBabyBearBatchRoot.random_input g context root queries claims parent before encoded
  have head : frames.reverse.head? = some
      ⟨4, NativeTranscript.utf8 "mw batch random linear test",
        TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
          TranscriptFrame.littleEndian 8 g.randomCount.val⟩ := by
    simp [frames, NativeBabyBearBatchRoot.randomFrames, List.reverse_append]
  have tail : (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
      TranscriptFrame.littleEndian 8 g.randomCount.val).drop 16 = TranscriptFrame.littleEndian 8 g.randomCount.val := by
    simpa only [TranscriptFrame.littleEndian_length] using
      (List.drop_left (l₁ := TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus)
        (l₂ := TranscriptFrame.littleEndian 8 g.randomCount.val))
  have parsed : TranscriptFrame.decodeAll request.key = some frames := by
    rw [keyEq, TranscriptFrame.decodeAll_encodeMany frames valid]
  unfold decodeCalibratedFieldRequest
  rw [parsed]
  simp only [Option.bind_eq_bind, Option.bind_some, head, tail, NativeIndexInputView.readU64_encode,
    show roleForCount g.randomCount = some role from roleForCount_geometry role]
  exact decodeFieldRequest_native g role _ _ _ context root queries claims parent before encoded valid

/-- The single-opening path uses the same calibrated sample-count map
but retains its own challenge label and bound parent. -/
def singleRequest (profile : Digest) (parsed : NativeBabyBearSingleFieldInput.View)
    (role : Role) : Request :=
  ⟨roleGeometry role, role, roleGeometry_height role, roleGeometry_supported role,
    roleGeometry_positiveBlock role,
    NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany parsed.before, profile⟩
      parsed.data.context parsed.data.root parsed.data.query parsed.data.claimed,
    parsed.data.context, parsed.data.root, NativeBabyBearSingleFieldInput.label⟩

def decodeSingleFieldRequest (profile : Digest) (input : Input) : Option Request := do
  let parsed ← NativeBabyBearSingleFieldInput.parse input
  let role ← roleForCount parsed.count
  let request := singleRequest profile parsed role
  if request.key = input then some request else none

def decodeOpeningFieldRequest (profile : Digest) (input : Input) : Option Request :=
  (decodeSingleFieldRequest profile input).orElse (fun _ => decodeCalibratedFieldRequest profile input)

theorem decodeOpeningFieldRequest_single (profile : Digest) (parsed : NativeBabyBearSingleFieldInput.View)
    (role : Role) (count : parsed.count = (roleGeometry role).randomCount)
    (positive : 0 < parsed.count.val) (valid : ∀ entry ∈ parsed.frames, TranscriptFrame.Valid entry) :
    let request := singleRequest profile parsed role
    decodeOpeningFieldRequest profile request.key = some request := by
  intro request
  have keyEq : request.key = (parsed.phase profile).pending.input := by
    unfold Request.key NativeBabyBearSingleFieldInput.View.phase
    change (NativePrimeRequest.phase _ _ _ _ (roleGeometry role).randomCount).pending.input =
      (NativePrimeRequest.phase _ _ _ _ parsed.count).pending.input
    rw [count]
    rfl
  have read := NativeBabyBearSingleFieldInput.parse_native parsed profile positive valid
  rw [← keyEq] at read
  have roleEq : roleForCount parsed.count = some role := count ▸ roleForCount_geometry role
  have selected : decodeSingleFieldRequest profile request.key = some request := by
    simp only [decodeSingleFieldRequest, read, Option.bind_eq_bind, Option.bind_some, roleEq]
    split
    · rfl
    · rename_i different
      exact False.elim (different rfl)
  simp only [decodeOpeningFieldRequest, selected, Option.orElse_some]

theorem decodeOpeningFieldRequest_batch (role : Role)
    (context root : Digest) (queries : NativeBabyBearColumnChecks.BatchQueries)
    (claims : NativeBabyBearColumnChecks.BatchClaims) (parent : NativeTranscript.Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ entry ∈ before ++ NativeBabyBearBatchRoot.frame context root queries claims ::
      NativeBabyBearBatchRoot.randomFrames (roleGeometry role), TranscriptFrame.Valid entry) :
    let request : Request := ⟨roleGeometry role, role, roleGeometry_height role, roleGeometry_supported role,
      roleGeometry_positiveBlock role, NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims,
      context, root, NativeTranscript.utf8 "mw batch random linear test"⟩
    decodeOpeningFieldRequest parent.profile request.key = some request := by
  intro request
  let frames := before ++ NativeBabyBearBatchRoot.frame context root queries claims ::
    NativeBabyBearBatchRoot.randomFrames (roleGeometry role)
  have keyEq : request.key = TranscriptFrame.encodeMany frames :=
    NativeBabyBearBatchRoot.random_input (roleGeometry role) context root queries claims parent before encoded
  have rejected : NativeBabyBearSingleFieldInput.parse request.key = none := by
    cases attempt : NativeBabyBearSingleFieldInput.parse request.key with
    | none => rfl
    | some parsed =>
      obtain ⟨readFrames, decoded, read⟩ := Option.bind_eq_some_iff.mp attempt
      rw [keyEq, TranscriptFrame.decodeAll_encodeMany frames valid] at decoded
      cases Option.some.inj decoded
      have same := (NativeBabyBearSingleFieldInput.readFrames_sound frames.reverse parsed read).1
      have head := congrArg (fun xs : List TranscriptFrame.Frame => xs.head?.map TranscriptFrame.Frame.label) same
      have apart : NativeTranscript.utf8 "mw batch random linear test" ≠ NativeBabyBearSingleFieldInput.label := by
        decide +kernel
      apply False.elim (apart ?_)
      simpa only [frames, NativeBabyBearBatchRoot.randomFrames, NativeBabyBearSingleFieldInput.View.frames,
        NativeBabyBearSingleFieldInput.fieldFrame, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.head?_cons, Option.map_some, Option.some.injEq] using head
  have selected : decodeSingleFieldRequest parent.profile request.key = none := by
    simp only [decodeSingleFieldRequest, rejected, Option.bind_eq_bind, Option.bind_none]
  simpa only [decodeOpeningFieldRequest, selected, Option.orElse] using
    decodeCalibratedFieldRequest_native role context root queries claims parent before encoded valid

def Request.view (dummy : Digest) (observed : List Observation) (request : Request)
    (mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key) : View :=
  ⟨request.geometry, request.role, request.height, request.supported, request.positiveBlock, request.parent, request.root,
    NativeBabyBearBatchRoot.fieldReadLog dummy request.context request.root observed request.key mentioned, request.label⟩

def fromRequest {S A : Type} (dummy : Digest) (candidate : Packet S A → Option Request) (packet : Packet S A) : Option View := by
  classical
  exact do
    let request ← candidate packet
    if mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key then
      some (request.view dummy packet.2 mentioned)
    else none

theorem fromRequest_selected {S A : Type} (dummy : Digest) (step : S → OracleMachine.Command S A)
    (candidate : Packet S A → Option Request) (packet : Packet S A) (request : Request)
    (chosen : candidate packet = some request)
    (first : CausalStreamExposure.firstRead step packet = some request.key)
    (mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key) :
    selected step (fromRequest dummy candidate) packet = some (request.view dummy packet.2 mentioned) := by
  simp only [selected, fromRequest, chosen, Option.bind_eq_bind, Option.bind_some, first, mentioned, dite_true]
  split
  · rfl
  · rename_i different
    exact False.elim (different rfl)

def event {S A : Type} (dummy : Digest) (step : S → OracleMachine.Command S A)
    (candidate : Packet S A → Option View) (packet : Packet S A) (world : World) : Prop :=
  match selected step candidate packet with
  | none => False
  | some view => view.far dummy ∧ view.proximity dummy world

def rate : ENNReal := 1 / (2 : ENNReal)^137

def charge {S A : Type} (step : S → OracleMachine.Command S A)
    (candidate : Packet S A → Option View) (packet : Packet S A) : ENNReal :=
  if (selected step candidate packet).isSome then rate else 0

theorem event_of_finished {S A : Type} (dummy : Digest)
    (step : S → OracleMachine.Command S A) (candidate : Packet S A → Option View)
    (packet : Packet S A) (world : World) (view : View)
    (first : CausalStreamExposure.firstRead step packet = some view.fieldPhase.pending.input)
    (chosen : candidate packet = some view) (far : view.far dummy)
    (fuel : ℕ) (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (batch : view.label = NativeTranscript.utf8 "mw batch random linear test")
    (count : view.geometry.randomCount.val = view.width * view.geometry.rows)
    (finished : (run (NativeBabyBearColumnChecks.batchRandom view.geometry fuel view.parent) world).run.1 =
      .finished state next)
    (close : view.matrixClose dummy (fun lane row =>
      NativeBabyBearColumnChecks.view (state.values.map fun (value : ℕ) =>
        NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
        (lane.val * view.geometry.rows + row.val))) :
    event dummy step candidate packet world := by
  have found : selected step candidate packet = some view := by
    simp [selected, first, chosen]
  rw [event, found]
  refine ⟨far, fuel, ?_⟩
  rw [View.fieldPhase, batch]
  change (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel view.width view.geometry.rows
    (NativeBabyBearBatchRandomLaw.phase view.geometry view.parent) world).elim False (view.matrixClose dummy)
  rw [NativeBabyBearBatchRandomLaw.finished_matrix view.geometry view.width fuel view.parent world count state next finished]
  exact close

theorem event_measurable {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (dummy : Digest)
    (step : S → OracleMachine.Command S A) (candidate : Packet S A → Option View) :
    MeasurableSet {world | event dummy step candidate (past world).run world} := by
  apply OracleProgramHistory.event_measurable replay
  intro packet
  cases found : selected step candidate packet with
  | none => simp [event, found]
  | some view =>
    by_cases far : view.far dummy
    · simpa only [event, found, far, true_and] using view.proximity_measurable dummy
    · simp [event, found, far]

def roleRate (role : Role) : ENNReal :=
  1 / (2 : ENNReal)^NativeBabyBearBatchRandomLaw.proximityBits role

def roleCharge {S A : Type} (step : S → OracleMachine.Command S A)
    (candidate : Packet S A → Option View) (packet : Packet S A) : ENNReal :=
  match selected step candidate packet with
  | none => 0
  | some view => roleRate view.role

theorem conditional_role_bound {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (world : World) (dummy : Digest)
    (step : S → OracleMachine.Command S A) (candidate : Packet S A → Option View) :
    (law[|{other | (past other).run = (past world).run}])
      {other | event dummy step candidate (past other).run other} ≤ roleCharge step candidate (past world).run := by
  rw [NativeShakeProjection.conditional_event_congr replay world _ (event dummy step candidate (past world).run)
    (fun other same => by rw [same])]
  cases found : selected step candidate (past world).run with
  | none => simp [event, roleCharge, found]
  | some view =>
    by_cases far : view.far dummy
    · have first : CausalStreamExposure.firstRead step (past world).run =
          some view.fieldPhase.pending.input := by
        obtain ⟨key, hit, matched⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨decoded, _, equal⟩ := Option.bind_eq_some_iff.mp matched
        split at equal
        next same => cases Option.some.inj equal; rw [hit, same]
        next => contradiction
      let _ := view.positiveBlock
      have positive : 0 < view.coefficients := by
        unfold View.coefficients
        cases view.role <;> decide +kernel
      have restrictions := NativeBrakedownCalibration.radius_valid .babyBear view.role
      have small : 3 * view.radius < 2^view.geometry.height - view.coefficients + 1 := by
        rw [view.height]
        exact restrictions.2
      let initial := { CheckpointExecution.empty NativeMerkleShapeFamily.shape with
        hash := JointHashCache.project (past world).run.2 }
      have probability := NativeBabyBearBatchRandomLaw.eventual_rectangular_far_source_probability_at_phase step replay world
        view.geometry view.width view.coefficients view.radius view.supported positive restrictions.1 small
        view.fieldPhase dummy view.root view.log NativeMerkleShapeFamily.shape initial rfl first far
      simp only [event, found, far, true_and, roleCharge, roleRate]
      refine probability.trans ?_
      rw [view.height]
      exact NativeBabyBearBatchRandomLaw.rectangular_role_precise_rate_le view.role
    · simp [event, found, far]

theorem roleCharge_le_charge {S A : Type} (step : S → OracleMachine.Command S A)
    (candidate : Packet S A → Option View) (packet : Packet S A) :
    roleCharge step candidate packet ≤ charge step candidate packet := by
  cases found : selected step candidate packet with
  | none => simp [roleCharge, charge, found]
  | some view =>
    simp only [roleCharge, charge, found, Option.isSome_some, ite_true, roleRate, rate]
    exact ENNReal.div_le_div_left (pow_le_pow_right' (by norm_num)
      (show 137 ≤ NativeBabyBearBatchRandomLaw.proximityBits view.role by cases view.role <;> decide)) 1

theorem conditional_bound {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (world : World) (dummy : Digest)
    (step : S → OracleMachine.Command S A) (candidate : Packet S A → Option View) :
    (law[|{other | (past other).run = (past world).run}])
      {other | event dummy step candidate (past other).run other} ≤ charge step candidate (past world).run :=
  (conditional_role_bound replay world dummy step candidate).trans
    (roleCharge_le_charge step candidate (past world).run)

open ClosedByteMachine (Instruction State Tape initialise take tickCost)
open ClosedByteMachineRequest (command)
open ClosedByteMachineGoldRisk (history history_run history_replay packet)

theorem lifetime_le_work (code : List Instruction) (publicData : Input) (privateData : Tape → Input)
    (dummy : Digest) (candidate : Packet State State → Option View) :
    law {world | ∃ fuel, event dummy (command code publicData) candidate
      (history code publicData privateData fuel world).run world} ≤
      rate * ClosedByteMachineWork.expectedWork code publicData privateData := by
  let past := history code publicData privateData
  let step := command code publicData
  let replay := history_replay code publicData privateData
  have union : {world | ∃ fuel, event dummy step candidate (past fuel world).run world} =
      ⋃ fuel, {world | event dummy step candidate (past fuel world).run world} := by ext world; simp
  have averaged (fuel : ℕ) :
      law {world | event dummy step candidate (past fuel world).run world} ≤
        ∫⁻ world, charge step candidate (past fuel world).run ∂law := by
    rw [OracleHistoryComposition.average_event (replay fuel) law _ (event_measurable (replay fuel) dummy step candidate)]
    exact lintegral_mono (fun world => conditional_bound (replay fuel) world dummy step candidate)
  have localCharge (fuel : ℕ) (world : World) :
      charge step candidate (past fuel world).run ≤ rate * (tickCost code publicData
        (run (take code publicData fuel (initialise code privateData)) world).run.1 : ENNReal) := by
    let state := (run (take code publicData fuel (initialise code privateData)) world).run.1
    cases stopped : state.stopped with
    | some stop =>
      change charge step candidate (history code publicData privateData fuel world).run ≤ _
      rw [history_run]
      change charge step candidate (packet state _) ≤ _
      simp [charge, selected, step, CausalStreamExposure.firstRead, CausalSeedExposure.request,
        packet, command, stopped]
    | none =>
      have cost : (1 : ENNReal) ≤ (tickCost code publicData state : ENNReal) := by
        exact_mod_cast Nat.succ_le_of_lt (ClosedByteMachine.tickCost_pos code publicData state stopped)
      refine (show charge step candidate (past fuel world).run ≤ rate from by unfold charge; split <;> simp).trans ?_
      simpa only [mul_one] using (mul_le_mul' (le_refl rate) cost)
  change law {world | ∃ fuel, event dummy step candidate (past fuel world).run world} ≤ _
  rw [union]
  calc
    _ ≤ ∑' fuel, law {world | event dummy step candidate (past fuel world).run world} := measure_iUnion_le _
    _ ≤ ∑' fuel, ∫⁻ world, charge step candidate (past fuel world).run ∂law :=
      ENNReal.tsum_le_tsum averaged
    _ = ∫⁻ world, (∑' fuel, charge step candidate (past fuel world).run) ∂law :=
      (lintegral_tsum (fun fuel =>
        (OracleExecutionLaw.score_measurable (replay fuel) (charge step candidate)).aemeasurable)).symm
    _ ≤ ∫⁻ world, rate * ClosedByteMachineWork.lifetimeWork code publicData privateData world ∂law := by
      apply lintegral_mono
      intro world
      calc
        _ ≤ ∑' fuel, rate * (tickCost code publicData
          (run (take code publicData fuel (initialise code privateData)) world).run.1 : ENNReal) :=
            ENNReal.tsum_le_tsum (fun fuel => localCharge fuel world)
        _ = _ := ENNReal.tsum_mul_left
        _ ≤ _ := mul_le_mul' le_rfl (ClosedByteMachineWork.stepCost_tsum_le code publicData privateData world)
    _ = _ := lintegral_const_mul _ (ClosedByteMachineWork.lifetimeWork_measurable code publicData privateData)

/-- Price the far-source event with its checkpoint reconstructed from the
actual instruction prefix. The request selector supplies the geometry. -/
theorem request_lifetime_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (dummy : Digest) (candidate : Packet State State → Option Request) :
    law {world | ∃ fuel, event dummy (command code publicData) (fromRequest dummy candidate)
      (history code publicData privateData fuel world).run world} ≤
      rate * ClosedByteMachineWork.expectedWork code publicData privateData :=
  lifetime_le_work code publicData privateData dummy (fromRequest dummy candidate)
/-- Transfer the actual field first-read checkpoint from the composed
trace to the attacker instruction that paid for the read. -/
theorem request_at_attacker_prefix {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : State → OracleProgram.Program A)
    (world : World) (dummy : Digest) (decode : Input → Option Request) (request : Request)
    (decoded : decode request.key = some request)
    (first : ProgramFirstStreamRead.First
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world request.key)
    (touched : CausalStreamExposure.seen (history code publicData privateData fuel world).run.2 request.key = true)
    (mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key)
    (witness : let log := (OracleProgram.runPrefix first.position
        (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world).run.2
      let view := request.view dummy log mentioned
      view.far dummy ∧ view.proximity dummy world) :
    ∃ index < fuel, event dummy (command code publicData) (fromRequest dummy (fun packet =>
      (CausalStreamExposure.firstRead (command code publicData) packet).bind decode))
      (history code publicData privateData index world).run world := by
  obtain ⟨index, bounded, selectedRead, sameLog⟩ :=
    ClosedByteMachineBabyBearReceiptWork.firstRead_at_attacker_prefix code publicData privateData fuel verify world
      request.key first touched
  let current := (history code publicData privateData index world).run
  let candidate : Packet State State → Option Request := fun packet =>
    (CausalStreamExposure.firstRead (command code publicData) packet).bind decode
  have chosen : candidate current = some request := by
    dsimp only [candidate]
    rw [show CausalStreamExposure.firstRead (command code publicData) current = some request.key from selectedRead,
      Option.bind_some, decoded]
  refine ⟨index, bounded, ?_⟩
  change event dummy (command code publicData) (fromRequest dummy candidate) current world
  rw [event, fromRequest_selected dummy (command code publicData) candidate current request chosen selectedRead mentioned]
  have logEq : current.2 = _ := sameLog
  rw [logEq]
  exact witness

/-- Price the far-source first-read event in composed executions uniformly
over handoff fuel, using the checkpoint shared with the attacker prefix. -/
theorem handoff_lifetime_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (verify : State → OracleProgram.Program A)
    (dummy : Digest) (decode : Input → Option Request) :
    law {world | ∃ fuel request,
      decode request.key = some request ∧
      CausalStreamExposure.seen (history code publicData privateData fuel world).run.2 request.key = true ∧
      ∃ first : ProgramFirstStreamRead.First
        (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world request.key,
      ∃ mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key,
      let log := (OracleProgram.runPrefix first.position
        (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world).run.2
      let view := request.view dummy log mentioned
      view.far dummy ∧ view.proximity dummy world} ≤
      rate * ClosedByteMachineWork.expectedWork code publicData privateData := by
  refine (measure_mono ?_).trans (request_lifetime_le_work code publicData privateData dummy (fun packet =>
      (CausalStreamExposure.firstRead (command code publicData) packet).bind decode))
  rintro world ⟨fuel, request, decoded, touched, first, mentioned, witness⟩
  obtain ⟨index, _, event⟩ := request_at_attacker_prefix code publicData privateData fuel verify world dummy decode request
    decoded first touched mentioned witness
  exact ⟨index, event⟩


/-- The handoff bound with the concrete field-key decoder for a trusted
BabyBear role. -/
theorem decoded_handoff_lifetime_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (verify : State → OracleProgram.Program A)
    (dummy profile : Digest) (g : NativeBrakedownParameters.Geometry) (role : NativeBrakedownCalibration.Role)
    (height : g.height = NativeBrakedownCalibration.height .babyBear role)
    (supported : g.height ≤ 26) (positiveBlock : NeZero g.blockWidth) :
    law {world | ∃ fuel request,
      decodeFieldRequest g role height supported positiveBlock profile request.key = some request ∧
      CausalStreamExposure.seen (history code publicData privateData fuel world).run.2 request.key = true ∧
      ∃ first : ProgramFirstStreamRead.First
        (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world request.key,
      ∃ mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key,
      let log := (OracleProgram.runPrefix first.position
        (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world).run.2
      let view := request.view dummy log mentioned
      view.far dummy ∧ view.proximity dummy world} ≤
      rate * ClosedByteMachineWork.expectedWork code publicData privateData :=
  handoff_lifetime_le_work code publicData privateData verify dummy
    (decodeFieldRequest g role height supported positiveBlock profile)

/-- One rate covers all four calibrated BabyBear roles because a field
first read selects at most one role. -/
theorem calibrated_handoff_lifetime_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (verify : State → OracleProgram.Program A)
    (dummy profile : Digest) :
    law {world | ∃ fuel request,
      decodeCalibratedFieldRequest profile request.key = some request ∧
      CausalStreamExposure.seen (history code publicData privateData fuel world).run.2 request.key = true ∧
      ∃ first : ProgramFirstStreamRead.First
        (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world request.key,
      ∃ mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key,
      let log := (OracleProgram.runPrefix first.position
        (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world).run.2
      let view := request.view dummy log mentioned
      view.far dummy ∧ view.proximity dummy world} ≤
      rate * ClosedByteMachineWork.expectedWork code publicData privateData :=
  handoff_lifetime_le_work code publicData privateData verify dummy
    (decodeCalibratedFieldRequest profile)
/-- The verifier position is relative to handoff. The length of the
attacker's observation log can vary with the world. -/
def verifierPacket {A B : Type} (attacker : OracleProgram.Program A) (verify : A → OracleProgram.Program B)
    (offset : ℕ) (world : World) : Execution (OracleProgram.Program B ⊕ B) :=
  run attacker world >>= fun value => OracleProgram.runPrefix offset (verify value) world

theorem verifierPacket_replay {A B : Type} (attacker : OracleProgram.Program A) (verify : A → OracleProgram.Program B)
    (offset : ℕ) : ObservationReplay.Replayable (verifierPacket attacker verify offset) :=
  ObservationReplay.bind_replay (OracleProgram.run_replay attacker)
    (fun value => OracleProgram.prefix_replay offset (verify value))

theorem verifierPacket_eq_prefix {A B : Type} (attacker : OracleProgram.Program A) (verify : A → OracleProgram.Program B)
    (offset : ℕ) (world : World) :
    (verifierPacket attacker verify offset world).run =
      (OracleProgram.runPrefix ((run attacker world).run.2.length + offset)
        (OracleProgram.bind attacker verify) world).run := by
  induction attacker with
  | pure value =>
    simp [verifierPacket, OracleProgram.bind, run, WriterT.run_pure]
    change _ = (OracleProgram.runPrefix (0 + offset) (verify value) world).run
    rw [Nat.zero_add]
  | start key tail ih =>
    simp only [verifierPacket, run, ObservationReplay.run_bind, ObservationReplay.start, WriterT.run_mk,
      List.singleton_append, List.length_cons, Nat.succ_add, OracleProgram.bind, OracleProgram.runPrefix]
    simpa only [verifierPacket, ObservationReplay.run_bind, List.cons_append] using
      congrArg (fun packet => (packet.1, NativeTranscript.Observation.start key :: packet.2)) ih
  | read key start count tail ih =>
    simp only [verifierPacket, run, ObservationReplay.run_bind, ObservationReplay.read, WriterT.run_mk,
      List.singleton_append, List.length_cons, Nat.succ_add, OracleProgram.bind, OracleProgram.runPrefix]
    simpa only [verifierPacket, ObservationReplay.run_bind, List.cons_append] using
      congrArg (fun packet => (packet.1, NativeTranscript.Observation.output key start
        (InputIndexedOracle.bytes world key start count) :: packet.2))
        (ih (InputIndexedOracle.bytes world key start count))
  | hash key tail ih =>
    simp only [verifierPacket, run, ObservationReplay.run_bind, ObservationReplay.hash, WriterT.run_mk,
      List.singleton_append, List.length_cons, Nat.succ_add, OracleProgram.bind, OracleProgram.runPrefix]
    simpa only [verifierPacket, ObservationReplay.run_bind, List.cons_append] using
      congrArg (fun packet => (packet.1, NativeTranscript.Observation.hash key
        (List.ofFn (InputIndexedOracle.sha512 world key)) :: packet.2))
        (ih (InputIndexedOracle.sha512 world key))

/-- A verifier-relative position, with any replayable handoff, costs at
most one calibrated far-source probability charge. -/
theorem verifier_offset_le {A B : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (verify : A → OracleProgram.Program B)
    (offset : ℕ) (dummy profile : Digest) :
    let packet := fun world => past world >>= fun value => OracleProgram.runPrefix offset (verify value) world
    let candidate := fun old =>
      (CausalStreamExposure.firstRead OracleProgramMachine.step old).bind (decodeCalibratedFieldRequest profile)
    law {world | event dummy OracleProgramMachine.step (fromRequest dummy candidate) (packet world).run world} ≤ rate := by
  intro packet candidate
  have packetReplay : ObservationReplay.Replayable packet :=
    ObservationReplay.bind_replay replay (fun value => OracleProgram.prefix_replay offset (verify value))
  rw [OracleHistoryComposition.average_event packetReplay law _
    (event_measurable packetReplay dummy OracleProgramMachine.step (fromRequest dummy candidate))]
  calc
    _ ≤ ∫⁻ world, charge OracleProgramMachine.step (fromRequest dummy candidate) (packet world).run ∂law :=
      lintegral_mono (fun world => conditional_bound packetReplay world dummy OracleProgramMachine.step (fromRequest dummy candidate))
    _ ≤ ∫⁻ _world, rate ∂law := lintegral_mono (fun _ => by unfold charge; split <;> simp)
    _ = _ := by simp


/-- A direct native verifier begins with a hash, a start, and its field
output. If the attacker left the stream unseen, this is its first read. -/
theorem direct_field_position {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (world : World) (key context digest : Input) (later : List Observation)
    (verifierLog : (run (verify (run attacker world).run.1) world).run.2 =
      .hash context digest :: .start key :: .output key 0 (InputIndexedOracle.bytes world key 0 4) :: later)
    (unseen : CausalStreamExposure.seen (run attacker world).run.2 key = false)
    (first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world key) :
    first.position = (run attacker world).run.2.length + 2 := by
  let before := (run attacker world).run.2
  let log := (run (OracleProgram.bind attacker verify) world).run.2
  have split : log = before ++ .hash context digest :: .start key ::
      .output key 0 (InputIndexedOracle.bytes world key 0 4) :: later := by
    change (run (OracleProgram.bind attacker verify) world).run.2 = _
    rw [OracleProgram.run_bind, ObservationReplay.run_bind, verifierLog]
  have lower : before.length ≤ first.position := by
    by_contra! early
    have atFirst := first.outputAt
    change log[first.position]? = _ at atFirst
    rw [split, List.getElem?_append_left early] at atFirst
    have hit := List.any_eq_false.mp unseen _ (List.mem_of_getElem? atFirst)
    have yes : CausalStreamExposure.touches key (.output key first.offset
        (InputIndexedOracle.bytes world key first.offset first.count)) = true := by
      simpa only [CausalStreamExposure.touches, decide_eq_true_eq, true_and, InputIndexedOracle.bytes_length] using first.positive
    rw [yes] at hit
    contradiction
  have atFirst := first.outputAt
  change log[first.position]? = _ at atFirst
  rw [split, List.getElem?_append_right lower] at atFirst
  have minPosition : before.length + 2 ≤ first.position := by
    by_contra! early
    have casesPosition : first.position - before.length = 0 ∨ first.position - before.length = 1 := by omega
    rcases casesPosition with zero | one
    · simp [zero] at atFirst
    · simp [one] at atFirst
  apply Nat.le_antisymm _ minPosition
  by_contra! late
  have fieldAt : log[before.length + 2]? = some (.output key 0 (InputIndexedOracle.bytes world key 0 4)) := by
    rw [split, List.getElem?_append_right (by omega)]
    simp
  have inPrefix : ((OracleProgram.runPrefix first.position (OracleProgram.bind attacker verify) world).run.2)[before.length + 2]? =
      some (.output key 0 (InputIndexedOracle.bytes world key 0 4)) := by
    rw [first.history, List.getElem?_take_of_lt late]
    exact fieldAt
  have absent := List.any_eq_false.mp first.fresh _ (List.mem_of_getElem? inPrefix)
  simp [CausalStreamExposure.touches, InputIndexedOracle.bytes_length] at absent


/-- If the direct verifier supplies the first field read, its proximity
event is charged once at verifier offset two. -/
theorem direct_verifier_field_le {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) :
    law {world | ∃ (request : Request) (contextBytes contextDigest : Input) (later : List Observation),
      decodeCalibratedFieldRequest profile request.key = some request ∧
      CausalStreamExposure.seen (run attacker world).run.2 request.key = false ∧
      (run (verify (run attacker world).run.1) world).run.2 =
        .hash contextBytes contextDigest :: .start request.key ::
          .output request.key 0 (InputIndexedOracle.bytes world request.key 0 4) :: later ∧
      ∃ first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world request.key,
      ∃ mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key,
        let log := (OracleProgram.runPrefix first.position (OracleProgram.bind attacker verify) world).run.2
        let view := request.view dummy log mentioned
        view.far dummy ∧ view.proximity dummy world} ≤ rate := by
  refine (measure_mono ?_).trans
    (verifier_offset_le (OracleProgram.run_replay attacker) verify 2 dummy profile)
  rintro world ⟨request, contextBytes, contextDigest, later, decoded, unseen, verifierLog, first, mentioned, near⟩
  have position := direct_field_position attacker verify world request.key contextBytes contextDigest later verifierLog unseen first
  let packet := (OracleProgram.runPrefix first.position (OracleProgram.bind attacker verify) world).run
  let candidate : Packet (OracleProgram.Program B) B → Option Request := fun old =>
    (CausalStreamExposure.firstRead OracleProgramMachine.step old).bind (decodeCalibratedFieldRequest profile)
  have chosen : candidate packet = some request := by
    dsimp only [candidate]
    rw [show CausalStreamExposure.firstRead OracleProgramMachine.step packet = some request.key from first.selected,
      Option.bind_some, decoded]
  change event dummy OracleProgramMachine.step (fromRequest dummy candidate) (verifierPacket attacker verify 2 world).run world
  rw [verifierPacket_eq_prefix, ← position]
  change event dummy OracleProgramMachine.step (fromRequest dummy candidate) packet world
  rw [event, fromRequest_selected dummy OracleProgramMachine.step candidate packet request chosen first.selected mentioned]
  exact near


def verifierCandidateUsing {B : Type} (decode : Input → Option Request)
    (old : Packet (OracleProgram.Program B) B) : Option Request :=
  (CausalStreamExposure.firstRead OracleProgramMachine.step old).bind decode

/-- Candidate selection for a verifier packet uses the same decoder as the
attacker accounting. -/
def verifierCandidate {B : Type} (profile : Digest) (old : Packet (OracleProgram.Program B) B) : Option Request :=
  verifierCandidateUsing (decodeCalibratedFieldRequest profile) old

/-- Count only decoded first reads in the actual verifier run. The
handoff history is retained for both selection and checkpoint recovery. -/
def verifierPositions_using {A B : Type} (past : World → Execution A) (verify : A → OracleProgram.Program B)
    (dummy : Digest) (decode : Input → Option Request) (world : World) : Finset ℕ :=
  (Finset.range (run (verify (past world).run.1) world).run.2.length).filter fun offset =>
    (selected OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode))
      ((past world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run)).isSome

def verifierPositions {A B : Type} (past : World → Execution A) (verify : A → OracleProgram.Program B)
    (dummy profile : Digest) (world : World) : Finset ℕ :=
  verifierPositions_using past verify dummy (decodeCalibratedFieldRequest profile) world

theorem verifierCharge_eq_using {A B : Type} (past : World → Execution A) (verify : A → OracleProgram.Program B)
    (dummy : Digest) (decode : Input → Option Request) (world : World) (offset : ℕ) :
    charge OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode))
      ((past world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run) =
      if offset ∈ verifierPositions_using past verify dummy decode world then rate else 0 := by
  by_cases inside : offset < (run (verify (past world).run.1) world).run.2.length
  · simp only [verifierPositions_using, Finset.mem_filter, Finset.mem_range, inside, true_and, charge]
  · have done := ProgramObservationClock.request_after_length
      (verify (past world).run.1) world offset (Nat.le_of_not_gt inside)
    have absent : CausalStreamExposure.firstRead OracleProgramMachine.step
        ((past world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run) = none := by
      simp only [CausalStreamExposure.firstRead, ObservationReplay.run_bind, done]
    rw [charge, selected, absent]
    simp only [Option.bind_eq_bind, Option.bind_none, Option.isSome_none, Bool.false_eq_true, ite_false,
      verifierPositions_using, Finset.mem_filter, Finset.mem_range, inside, false_and]

theorem verifierCharge_eq {A B : Type} (past : World → Execution A) (verify : A → OracleProgram.Program B)
    (dummy profile : Digest) (world : World) (offset : ℕ) :
    charge OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      ((past world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run) =
      if offset ∈ verifierPositions past verify dummy profile world then rate else 0 :=
  verifierCharge_eq_using past verify dummy (decodeCalibratedFieldRequest profile) world offset

/-- Sum the role-specific rates at their actual verifier packets. The
counts for source and helper roles can therefore be priced independently. -/
theorem verifier_lifetime_le_roleCharge_using {A B : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (verify : A → OracleProgram.Program B)
    (dummy : Digest) (decode : Input → Option Request) :
    let packet := fun offset world => past world >>= fun value => OracleProgram.runPrefix offset (verify value) world
    let candidate := fromRequest dummy (fun old : Packet (OracleProgram.Program B) B =>
      (CausalStreamExposure.firstRead OracleProgramMachine.step old).bind decode)
    law {world | ∃ offset, event dummy OracleProgramMachine.step candidate (packet offset world).run world} ≤
      ∫⁻ world, (∑' offset, roleCharge OracleProgramMachine.step candidate (packet offset world).run) ∂law := by
  intro packet candidate
  let step := @OracleProgramMachine.step B
  have replayAt (offset : ℕ) : ObservationReplay.Replayable (packet offset) :=
    ObservationReplay.bind_replay replay (fun value => OracleProgram.prefix_replay offset (verify value))
  let tested (offset : ℕ) : Set World := {world | event dummy step candidate (packet offset world).run world}
  have union : {world | ∃ offset, event dummy step candidate (packet offset world).run world} = ⋃ offset, tested offset := by
    ext world
    simp [tested]
  have localBound (offset : ℕ) :
      law (tested offset) ≤ ∫⁻ world, roleCharge step candidate (packet offset world).run ∂law := by
    rw [OracleHistoryComposition.average_event (replayAt offset) law _
      (event_measurable (replayAt offset) dummy step candidate)]
    exact lintegral_mono (fun world => conditional_role_bound (replayAt offset) world dummy step candidate)
  change law {world | ∃ offset, event dummy step candidate (packet offset world).run world} ≤ _
  rw [union]
  calc
    _ ≤ ∑' offset, law (tested offset) := measure_iUnion_le _
    _ ≤ ∑' offset, ∫⁻ world, roleCharge step candidate (packet offset world).run ∂law := ENNReal.tsum_le_tsum localBound
    _ = _ := (lintegral_tsum (fun offset =>
      (OracleExecutionLaw.score_measurable (replayAt offset) (roleCharge step candidate)).aemeasurable)).symm

theorem verifier_lifetime_le_roleCharge {A B : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (verify : A → OracleProgram.Program B)
    (dummy profile : Digest) :
    let packet := fun offset world => past world >>= fun value => OracleProgram.runPrefix offset (verify value) world
    let candidate := fromRequest dummy (verifierCandidate (B := B) profile)
    law {world | ∃ offset, event dummy OracleProgramMachine.step candidate (packet offset world).run world} ≤
      ∫⁻ world, (∑' offset, roleCharge OracleProgramMachine.step candidate (packet offset world).run) ∂law :=
  verifier_lifetime_le_roleCharge_using replay verify dummy (decodeCalibratedFieldRequest profile)

/-- One decoded field read is charged once, whether it belongs to a
single opening or a batch. -/
theorem verifier_lifetime_le_opening_roleCharge {A B : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (verify : A → OracleProgram.Program B)
    (dummy profile : Digest) :
    let packet := fun offset world => past world >>= fun value => OracleProgram.runPrefix offset (verify value) world
    let candidate := fromRequest dummy (fun old : Packet (OracleProgram.Program B) B =>
      (CausalStreamExposure.firstRead OracleProgramMachine.step old).bind (decodeOpeningFieldRequest profile))
    law {world | ∃ offset, event dummy OracleProgramMachine.step candidate (packet offset world).run world} ≤
      ∫⁻ world, (∑' offset, roleCharge OracleProgramMachine.step candidate (packet offset world).run) ∂law :=
  verifier_lifetime_le_roleCharge_using replay verify dummy (decodeOpeningFieldRequest profile)

/-- Charge all verifier-side selected field reads using the expected
number of actual selected positions, for any replayable handoff. -/
theorem verifier_lifetime_le_count {A B : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (verify : A → OracleProgram.Program B)
    (dummy profile : Digest) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      ((past world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run) world} ≤
      ∫⁻ world, ((verifierPositions past verify dummy profile world).card : ENNReal) * rate ∂law := by
  apply (verifier_lifetime_le_roleCharge replay verify dummy profile).trans
  apply lintegral_mono
  intro world
  calc
    _ ≤ ∑' offset, charge OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
        ((past world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run) :=
      ENNReal.tsum_le_tsum (fun _ => roleCharge_le_charge _ _ _)
    _ = _ := by
      simp only [verifierCharge_eq]
      rw [tsum_eq_sum (s := verifierPositions past verify dummy profile world) (fun offset outside => ite_eq_right outside)]
      calc
        _ = ∑ _offset ∈ verifierPositions past verify dummy profile world, rate := by
          exact Finset.sum_congr rfl (fun _ member => ite_eq_left member)
        _ = _ := by simp [nsmul_eq_mul]

/-- A protocol-specific count of eligible verifier positions suffices to
instantiate the lifetime bound, including executions with longer logs. -/
theorem verifier_lifetime_le_budget {A B : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (verify : A → OracleProgram.Program B)
    (dummy profile : Digest) (budget : ℕ)
    (bounded : ∀ world, (verifierPositions past verify dummy profile world).card ≤ budget) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      ((past world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run) world} ≤
      (budget : ENNReal) * rate := by
  apply (verifier_lifetime_le_count replay verify dummy profile).trans
  calc
    _ ≤ ∫⁻ _world, (budget : ENNReal) * rate ∂law :=
      lintegral_mono (fun world => mul_le_mul' (Nat.cast_le.mpr (bounded world)) le_rfl)
    _ = _ := by simp


/-- A pointwise accounting of the eligible verifier positions also
gives a bound in expected work. -/
theorem verifier_lifetime_le_work {A B : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (verify : A → OracleProgram.Program B)
    (dummy profile : Digest) (work : World → ENNReal) (measurableWork : Measurable work)
    (bounded : ∀ world, ((verifierPositions past verify dummy profile world).card : ENNReal) ≤ work world) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      ((past world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run) world} ≤
      rate * ∫⁻ world, work world ∂law := by
  apply (verifier_lifetime_le_count replay verify dummy profile).trans
  calc
    _ ≤ ∫⁻ world, rate * work world ∂law := lintegral_mono (fun world => by
      rw [mul_comm rate]
      exact mul_le_mul' (bounded world) le_rfl)
    _ = _ := lintegral_const_mul _ measurableWork


/-- Every charged offset names a calibrated key and a positive output
in the verifier's own log. The whole handoff log is used for freshness. -/
theorem verifierPosition_read_using {A B : Type} (attacker : OracleProgram.Program A) (verify : A → OracleProgram.Program B)
    (dummy : Digest) (decode : Input → Option Request) (world : World) (offset : ℕ)
    (member : offset ∈ verifierPositions_using (run attacker) verify dummy decode world) :
    ∃ request : Request,
      decode request.key = some request ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step (verifierPacket attacker verify offset world).run =
        some request.key ∧
      ∃ start values, values ≠ [] ∧
        Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 := by
  let packet := (verifierPacket attacker verify offset world).run
  have chosen : (selected OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode)) packet).isSome = true :=
    (Finset.mem_filter.mp member).2
  obtain ⟨view, found⟩ := Option.isSome_iff_exists.mp chosen
  obtain ⟨key, first, rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨candidate, decoded, check⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨request, parsed, recovered⟩ := Option.bind_eq_some_iff.mp decoded
  change CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key at first
  change (CausalStreamExposure.firstRead OracleProgramMachine.step packet).bind
    (decode) = some request at parsed
  rw [first, Option.bind_some] at parsed
  have keyEq : key = request.key := by
    change (if mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key then
      some (request.view dummy packet.2 mentioned) else none) = some candidate at recovered
    split at recovered
    next mentioned =>
      cases Option.some.inj recovered
      split at check
      next same => exact same
      next => contradiction
    next => contradiction
  subst key
  refine ⟨request, parsed, first, ?_⟩
  have combined := verifierPacket_eq_prefix attacker verify offset world
  rw [show packet = _ from combined] at first
  obtain ⟨read, position⟩ := ProgramStreamReadCoverage.first (OracleProgram.bind attacker verify) world
    ((run attacker world).run.2.length + offset) request.key first
  have observed := read.outputAt
  rw [position, OracleProgram.run_bind, ObservationReplay.run_bind, List.getElem?_append_right (by omega)] at observed
  refine ⟨read.offset, _, ?_, List.mem_of_getElem? observed⟩
  apply List.ne_nil_of_length_pos
  simpa only [InputIndexedOracle.bytes_length] using read.positive

theorem verifierPosition_read {A B : Type} (attacker : OracleProgram.Program A) (verify : A → OracleProgram.Program B)
    (dummy profile : Digest) (world : World) (offset : ℕ)
    (member : offset ∈ verifierPositions (run attacker) verify dummy profile world) :
    ∃ request : Request,
      decodeCalibratedFieldRequest profile request.key = some request ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step (verifierPacket attacker verify offset world).run =
        some request.key ∧
      ∃ start values, values ≠ [] ∧
        Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 :=
  verifierPosition_read_using attacker verify dummy (decodeCalibratedFieldRequest profile) world offset member

def verifierReadKey {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (world : World) (offset : ℕ) : Input :=
  (CausalStreamExposure.firstRead OracleProgramMachine.step (verifierPacket attacker verify offset world).run).getD []

theorem verifierReadKey_injective_using {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy : Digest) (decode : Input → Option Request) (world : World) :
    Set.InjOn (verifierReadKey attacker verify world)
      ↑(verifierPositions_using (run attacker) verify dummy decode world) := by
  intro left leftMem right rightMem equal
  obtain ⟨leftRequest, _, leftRead, _⟩ := verifierPosition_read_using attacker verify dummy decode world left leftMem
  obtain ⟨rightRequest, _, rightRead, _⟩ := verifierPosition_read_using attacker verify dummy decode world right rightMem
  have sameKey : leftRequest.key = rightRequest.key := by
    simpa only [verifierReadKey, leftRead, rightRead, Option.getD_some] using equal
  rw [← sameKey, verifierPacket_eq_prefix] at rightRead
  rw [verifierPacket_eq_prefix] at leftRead
  obtain ⟨first, firstAt⟩ := ProgramStreamReadCoverage.first _ world _ _ leftRead
  obtain ⟨second, secondAt⟩ := ProgramStreamReadCoverage.first _ world _ _ rightRead
  have position := first.position_unique second
  rw [firstAt, secondAt] at position
  exact Nat.add_left_cancel position

theorem verifierReadKey_injective {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) (world : World) :
    Set.InjOn (verifierReadKey attacker verify world)
      ↑(verifierPositions (run attacker) verify dummy profile world) :=
  verifierReadKey_injective_using attacker verify dummy (decodeCalibratedFieldRequest profile) world

/-- Any finite set covering the calibrated field keys produced by the
verifier also bounds the charged offsets, even with repeated partial reads. -/
theorem verifierPositions_card_le_keys {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) (world : World) (keys : Finset Input)
    (covered : ∀ (request : Request) start values,
      decodeCalibratedFieldRequest profile request.key = some request →
      values ≠ [] →
      Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 →
      request.key ∈ keys) :
    (verifierPositions (run attacker) verify dummy profile world).card ≤ keys.card := by
  refine Finset.card_le_card_of_injOn (verifierReadKey attacker verify world) ?_
    (verifierReadKey_injective attacker verify dummy profile world)
  intro offset member
  obtain ⟨request, decoded, first, start, values, positive, observed⟩ :=
    verifierPosition_read attacker verify dummy profile world offset member
  change verifierReadKey attacker verify world offset ∈ keys
  simpa only [verifierReadKey, first, Option.getD_some] using covered request start values decoded positive observed

/-- A bound on distinct calibrated keys in the verifier trace gives a
probability budget without counting repeated reads or bounding trace length. -/
theorem verifier_lifetime_le_key_budget {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) (budget : ℕ) (keys : World → Finset Input)
    (covered : ∀ world (request : Request) start values,
      decodeCalibratedFieldRequest profile request.key = some request →
      values ≠ [] →
      Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 →
      request.key ∈ keys world)
    (bounded : ∀ world, (keys world).card ≤ budget) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      (verifierPacket attacker verify offset world).run world} ≤ (budget : ENNReal) * rate :=
  verifier_lifetime_le_budget (OracleProgram.run_replay attacker) verify dummy profile budget (fun world =>
    (verifierPositions_card_le_keys attacker verify dummy profile world (keys world) (covered world)).trans (bounded world))


private theorem pure_log {A : Type} (value : A) (world : World) :
    (run (.pure value) world).run.2 = [] := rfl

/-- Column authentication compiles only hash calls. -/
private theorem compiled_no_output {A : Type}
    (program : OracleComp (Input →ₒ Digest) A) (world : World) (key : Input) (start : ℕ) (values : Input) :
    Observation.output key start values ∉ (run (NativeHashOracleBridge.compile program) world).run.2 := by
  induction program using OracleComp.inductionOn with
  | pure value => simp [NativeHashOracleBridge.compile_pure, pure_log]
  | query_bind input next ih =>
    simp only [NativeHashOracleBridge.compile_query, run, ObservationReplay.hash, ObservationReplay.run_bind,
      WriterT.run_mk, List.singleton_append, List.mem_cons, reduceCtorEq, false_or]
    exact ih _

private theorem column_no_output (g : NativeBrakedownParameters.Geometry) (width index : ℕ)
    (responses : NativeBabyBearColumnChecks.Responses) (root : Digest) (column : NativeBabyBearColumnAuthentication.Column)
    (world : World) (key : Input) (start : ℕ) (values : Input) :
    Observation.output key start values ∉
      (run (NativeBabyBearColumnChecks.verify g width index responses root column) world).run.2 := by
  rw [NativeBabyBearColumnChecks.verify_run]
  unfold NativeBabyBearColumnAuthentication.verify
  split
  · simp [pure_log]
  · exact compiled_no_output _ _ _ _ _

private theorem columns_no_output (g : NativeBrakedownParameters.Geometry) (width : ℕ)
    (responses : NativeBabyBearColumnChecks.Responses) (root : Digest)
    (jobs : List (Fin (2^g.height) × NativeBabyBearColumnAuthentication.Column))
    (world : World) (key : Input) (start : ℕ) (values : Input) :
    Observation.output key start values ∉
      (run (NativeBabyBearColumnChecks.verifyColumns g width responses root jobs) world).run.2 := by
  induction jobs with
  | nil => simp [NativeBabyBearColumnChecks.verifyColumns, pure_log]
  | cons job jobs ih =>
    simp only [NativeBabyBearColumnChecks.verifyColumns, OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append]
    push Not
    refine ⟨column_no_output g width _ _ _ _ world key start values, ?_⟩
    split
    · exact ih
    · simp [pure_log]

private theorem draws_no_output (g : NativeBrakedownParameters.Geometry) (width : ℕ)
    (responses : NativeBabyBearColumnChecks.Responses) (root : Digest) {count : ℕ}
    (draw : Fin count → Fin (2^g.height)) (columns : List NativeBabyBearColumnAuthentication.Column)
    (world : World) (key : Input) (start : ℕ) (values : Input) :
    Observation.output key start values ∉
      (run (NativeBabyBearColumnChecks.verifyDraws g width responses root draw columns) world).run.2 := by
  unfold NativeBabyBearColumnChecks.verifyDraws
  dsimp only
  split
  · exact columns_no_output _ _ _ _ _ _ _ _ _
  · simp [pure_log]

private theorem index_output_key (parent : NativeTranscript.Transcript) (domain count : NativeUsizeMessage.Usize)
    (world : World) (key : Input) (start : ℕ) (values : Input)
    (present : Observation.output key start values ∈
      (run (NativeIndexRequest.request parent NativeGoldPcsColumns.label domain count) world).run.2) :
    key = NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label domain count := by
  by_cases valid : NativeIndexRequest.check domain count = true
  · rw [NativePrequeryIndexLaw.request_run _ _ _ _ _ valid] at present
    simp only [NativePrequeryIndexLaw.outcome, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at present
    exact (Observation.output.inj present).1
  · simp [NativeIndexRequest.request, valid, pure_log] at present

theorem batch_output_key (g : NativeBrakedownParameters.Geometry) (coefficientBlocks leftVars : ℕ) {width : ℕ}
    (queries : List (List (NativeBabyBearColumnChecks.QueryPair width))) (random : List NativeFieldRepresentation.BabyWord)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize) (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (world : World) (key : Input) (start : ℕ) (values : Input)
    (present : Observation.output key start values ∈
      (run (NativeBabyBearColumnChecks.verifyBatch g coefficientBlocks leftVars queries random raw parent domain count root columns) world).run.2) :
    key = NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses parent raw)
      NativeGoldPcsColumns.label domain count := by
  unfold NativeBabyBearColumnChecks.verifyBatch at present
  split at present
  · simp [pure_log] at present
  split at present
  · simp [pure_log] at present
  split at present
  · simp [pure_log] at present
  simp only [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append] at present
  rcases present with index | tail
  · exact index_output_key _ _ _ _ _ _ _ index
  · split at tail
    · simp [pure_log] at tail
    · split at tail
      · simp [pure_log] at tail
      · exact False.elim (draws_no_output _ _ _ _ _ _ _ _ _ _ tail)


/-- A native BabyBear call contributes at most its one field
key to the calibrated key budget. The receipt and index keys are rejected
by the field decoder, and the column checks only make hash calls. -/
private theorem call_field_key_using (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : NativeTranscript.Transcript)
    (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (world : World) (g : NativeBrakedownParameters.Geometry)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g)
    (decode : Input → Option Request)
    (noReceipt : ∀ consumed, decode (NativeReceiptPrefixView.key consumed) = none)
    (noShort : ∀ (frames : List TranscriptFrame.Frame) (last : TranscriptFrame.Frame),
      (∀ entry ∈ frames ++ [last], TranscriptFrame.Valid entry) →
      last.message.length ≤ 16 → decode (TranscriptFrame.encodeMany (frames ++ [last])) = none) :
    let key := (NativeBabyBearBatchRandomLaw.phase g (NativeBabyBearColumnChecks.bindBatchQueries parent
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims)).pending.input
    ∀ (request : Request) start values,
      decode request.key = some request →
      Observation.output request.key start values ∈
        (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.2 →
      request.key = key := by
  dsimp only
  by_cases admitted : NativeBabyBearColumnChecks.admitCode parameters.code = true
  ·
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
    let collector := NativeBabyBearColumnChecks.batchRandom g fuel bound
    let key := (NativeBabyBearBatchRandomLaw.phase g bound).pending.input
    intro request start values decoded observed
    have fieldOnly (present : Observation.output request.key start values ∈ (run collector world).run.2) :
        request.key = key := by
      have located := NativeFieldObservationScope.request_output_key NativeFields.babyBearModulus fuel
        (NativePrimeRequest.prepare bound .vector) (NativeTranscript.utf8 "mw batch random linear test")
        g.randomCount.val world request.key values start present
      rcases located with field | ⟨consumed, receipt⟩
      · exact field
      · rw [show request.key = NativeReceiptPrefixView.key consumed from receipt,
          noReceipt] at decoded
        contradiction
    have claimObserved : Observation.output request.key start values ∈
        (run (NativeBabyBearColumnChecks.verifyBatchClaims g parameters.width.val parameters.numVariables.val
          parameters.code.messageBlocks.val parameters.leftVariables.val fuel queries claims raw parent context root
          parameters.code.blocks parameters.queries columns) world).run.2 := by
      simpa only [NativeBabyBearColumnChecks.verifyFromParameters, ite_eq_left admitted, built, run,
        ObservationReplay.run_bind, ObservationReplay.hash, WriterT.run_mk, List.singleton_append,
        List.mem_cons, reduceCtorEq, false_or, context] using observed
    cases parsed : NativeBabyBearColumnChecks.interpretBatch parameters.width.val parameters.numVariables.val queries claims with
    | none =>
      simp only [NativeBabyBearColumnChecks.verifyBatchClaims, parsed, pure_log, List.not_mem_nil] at claimObserved
    | some checked =>
      by_cases bad : parameters.leftVariables.val > parameters.numVariables.val ∨
          g.randomCount.val ≠ parameters.width.val * g.rows
      · simp only [NativeBabyBearColumnChecks.verifyBatchClaims, parsed, OracleProgram.run_bind, ObservationReplay.run_bind,
          NativeBabyBearColumnChecks.verifyBoundBatch, ite_eq_left bad, pure_log, List.append_nil,
          List.not_mem_nil] at claimObserved
      have inner : Observation.output request.key start values ∈
          (run (NativeBabyBearColumnChecks.verifyBoundBatch g parameters.width.val parameters.numVariables.val
            parameters.code.messageBlocks.val parameters.leftVariables.val fuel queries claims raw parent context root
            parameters.code.blocks parameters.queries columns) world).run.2 := by
        simpa only [NativeBabyBearColumnChecks.verifyBatchClaims, parsed, OracleProgram.run_bind,
          ObservationReplay.run_bind, pure_log, List.append_nil] using claimObserved
      simp only [NativeBabyBearColumnChecks.verifyBoundBatch, ite_eq_right bad, parsed,
        OracleProgram.run_bind, ObservationReplay.run_bind] at inner
      change Observation.output request.key start values ∈ (run collector world).run.2 ++
        (run (match (run collector world).run.1 with
          | .suspended _ => .pure false
          | .finished state next =>
            NativeBabyBearColumnChecks.verifyBatch g parameters.code.messageBlocks.val parameters.leftVariables.val
              checked (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
              raw next parameters.code.blocks parameters.queries root columns) world).run.2 at inner
      cases finished : (run collector world).run.1 with
      | suspended state =>
        apply fieldOnly
        simpa only [finished, pure_log, List.append_nil] using inner
      | finished state next =>
        rw [finished, List.mem_append] at inner
        rcases inner with sampled | checkedOutput
        · exact fieldOnly sampled
        ·
            have index := batch_output_key g parameters.code.messageBlocks.val parameters.leftVariables.val
              checked _ raw next parameters.code.blocks parameters.queries root columns world request.key start values checkedOutput
            have spelling := NativeBabyBearBatchRoot.index_spelling_of_finished_random g fuel context root queries claims parent before encoded
              raw parameters.code.blocks parameters.queries world state next finished
            let fieldFrames := before ++ NativeBabyBearBatchRoot.frame context root queries claims :: NativeBabyBearBatchRoot.randomFrames g
            let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
            let suffix := NativeBabyBearBatchRoot.indexSuffix receipt raw parameters.code.blocks parameters.queries
            let last : TranscriptFrame.Frame := ⟨2, NativeGoldPcsColumns.label,
              TranscriptFrame.littleEndian 8 (parameters.queries.val * 8)⟩
            have appendLast : fieldFrames ++ suffix = (fieldFrames ++ suffix.take 3) ++ [last] := by
              simp [suffix, last, NativeBabyBearBatchRoot.indexSuffix, List.append_assoc]
            have valid := NativeBabyBearBatchRoot.receiptIndexFrames_valid g context root queries claims before validBefore (batchFits context)
              raw responseFits parameters.code.blocks parameters.queries world state.phase.consumed
            change ∀ entry ∈ fieldFrames ++ suffix, TranscriptFrame.Valid entry at valid
            rw [appendLast] at valid
            have short : last.message.length ≤ 16 := by
              change (TranscriptFrame.littleEndian 8 (parameters.queries.val * 8)).length ≤ 16
              rw [TranscriptFrame.littleEndian_length]
              decide
            change NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses next raw)
              NativeGoldPcsColumns.label parameters.code.blocks parameters.queries =
                TranscriptFrame.encodeMany (fieldFrames ++ suffix) at spelling
            rw [index, spelling, appendLast, noShort _ last valid short] at decoded
            contradiction
  · intro request start values _ observed
    simp only [NativeBabyBearColumnChecks.verifyFromParameters, ite_eq_right admitted,
      pure_log, List.not_mem_nil] at observed

theorem call_field_key (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : NativeTranscript.Transcript)
    (root profile : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (world : World) :
    ∃ key, ∀ (request : Request) start values,
      decodeCalibratedFieldRequest profile request.key = some request →
      Observation.output request.key start values ∈
        (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.2 →
      request.key = key := by
  cases built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
  | none =>
    refine ⟨[], ?_⟩
    intro request start values _ observed
    by_cases admitted : NativeBabyBearColumnChecks.admitCode parameters.code = true
    · simp only [NativeBabyBearColumnChecks.verifyFromParameters, ite_eq_left admitted, built,
        pure_log, List.not_mem_nil] at observed
    · simp only [NativeBabyBearColumnChecks.verifyFromParameters, ite_eq_right admitted,
        pure_log, List.not_mem_nil] at observed
  | some g =>
    exact ⟨_, call_field_key_using parameters fuel queries claims raw parent root columns before encoded validBefore
      batchFits responseFits world g built (decodeCalibratedFieldRequest profile)
      (decodeCalibratedFieldRequest_receipt profile) (decodeCalibratedFieldRequest_short_last profile)⟩


/-- A direct native verifier call has a one-key budget in every world. -/
theorem call_lifetime_le {A : Type} (attacker : OracleProgram.Program A)
    (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : NativeTranscript.Transcript)
    (root dummy profile : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    let verify := fun _ : A => NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      (verifierPacket attacker verify offset world).run world} ≤ rate := by
  intro verify
  classical
  let cover world := call_field_key parameters fuel queries claims raw parent root profile columns before encoded validBefore
    batchFits responseFits world
  let keys : World → Finset Input := fun world => {Classical.choose (cover world)}
  have covered (world : World) (request : Request) (start : ℕ) (values : Input)
      (decoded : decodeCalibratedFieldRequest profile request.key = some request)
      (observed : Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2) :
      request.key ∈ keys world := by
    exact Finset.mem_singleton.mpr (Classical.choose_spec (cover world) request start values decoded observed)
  simpa only [Nat.cast_one, one_mul] using
    verifier_lifetime_le_key_budget attacker verify dummy profile 1 keys (fun world request start values decoded _ observed =>
      covered world request start values decoded observed) (fun _ => by simp [keys])


/-- Every positive calibrated field output of this execution is covered
by a finite key set of the stated size. -/
def FieldKeyBudget {A : Type} (profile : Digest) (program : OracleProgram.Program A)
    (world : World) (budget : ℕ) : Prop :=
  ∃ keys : Finset Input, keys.card ≤ budget ∧
    ∀ (request : Request) start values,
      decodeCalibratedFieldRequest profile request.key = some request →
      values ≠ [] →
      Observation.output request.key start values ∈ (run program world).run.2 →
      request.key ∈ keys

theorem FieldKeyBudget.pure {A : Type} (profile : Digest) (value : A) (world : World) :
    FieldKeyBudget profile (.pure value) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro request start values _ _ observed
  rw [pure_log] at observed
  cases observed

theorem FieldKeyBudget.hashOnly {A : Type} (profile : Digest) (program : OracleComp (Input →ₒ Digest) A) (world : World) :
    FieldKeyBudget profile (NativeHashOracleBridge.compile program) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro request start values _ _ observed
  exact False.elim (compiled_no_output program world request.key start values observed)

/-- A read contributes no calibrated field keys when its input is rejected
by the field decoder. The continuation still sees the actual bytes. -/
theorem FieldKeyBudget.otherRead {A : Type} (profile : Digest) (input : Input) (start count : ℕ)
    (next : Input → OracleProgram.Program A) (world : World) (budget : ℕ)
    (rejected : decodeCalibratedFieldRequest profile input = none)
    (tail : FieldKeyBudget profile (next (InputIndexedOracle.bytes world input start count)) world budget) :
    FieldKeyBudget profile (.read input start count next) world budget := by
  obtain ⟨keys, size, covers⟩ := tail
  refine ⟨keys, size, ?_⟩
  intro request offset values decoded positive observed
  simp only [run, ObservationReplay.read, ObservationReplay.run_bind, WriterT.run_mk,
    List.singleton_append, List.mem_cons] at observed
  rcases observed with same | rest
  · rw [(Observation.output.inj same).1, rejected] at decoded
    contradiction
  · exact covers request offset values decoded positive rest

/-- The next stage may depend on the actual previous result, including
oracle values. Coincident keys in the two stages are counted once. -/
theorem FieldKeyBudget.bind {A B : Type} (profile : Digest) (world : World)
    (first : OracleProgram.Program A) (next : A → OracleProgram.Program B) (left right : ℕ)
    (firstBudget : FieldKeyBudget profile first world left)
    (nextBudget : FieldKeyBudget profile (next (run first world).run.1) world right) :
    FieldKeyBudget profile (OracleProgram.bind first next) world (left + right) := by
  classical
  obtain ⟨firstKeys, firstCount, firstCovered⟩ := firstBudget
  obtain ⟨nextKeys, nextCount, nextCovered⟩ := nextBudget
  refine ⟨firstKeys ∪ nextKeys, (Finset.card_union_le _ _).trans (Nat.add_le_add firstCount nextCount), ?_⟩
  intro request start values decoded positive observed
  rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append] at observed
  rcases observed with old | new
  · exact Finset.mem_union.mpr (Or.inl (firstCovered request start values decoded positive old))
  · exact Finset.mem_union.mpr (Or.inr (nextCovered request start values decoded positive new))

theorem FieldKeyBudget.call (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : NativeTranscript.Transcript)
    (root profile : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (world : World) :
    FieldKeyBudget profile
      (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns) world 1 := by
  obtain ⟨key, covers⟩ := call_field_key parameters fuel queries claims raw parent root profile columns before encoded
    validBefore batchFits responseFits world
  refine ⟨{key}, by simp, ?_⟩
  intro request start values decoded _ observed
  exact Finset.mem_singleton.mpr (covers request start values decoded observed)

/-- A sequential Boolean verifier that stops on rejection can be
accounted for by its stage budgets. -/
theorem FieldKeyBudget.verifySequence (profile : Digest) (world : World)
    (stages : List (OracleProgram.Program Bool × ℕ))
    (covered : ∀ stage ∈ stages, FieldKeyBudget profile stage.1 world stage.2) :
    FieldKeyBudget profile
      (stages.foldr (fun stage tail =>
        OracleProgram.bind stage.1 fun accepted => if accepted then tail else .pure false) (.pure true))
      world (stages.map Prod.snd).sum := by
  induction stages with
  | nil => exact FieldKeyBudget.pure profile true world
  | cons stage later ih =>
    let tail := later.foldr (fun stage rest =>
      OracleProgram.bind stage.1 fun accepted => if accepted then rest else .pure false) (.pure true)
    have tailBudget := ih (fun item present => covered item (List.mem_cons_of_mem _ present))
    have firstBudget := covered stage List.mem_cons_self
    apply FieldKeyBudget.bind profile world stage.1 (fun accepted => if accepted then tail else .pure false)
      stage.2 (later.map Prod.snd).sum firstBudget
    split
    · exact tailBudget
    · obtain ⟨keys, size, covers⟩ := FieldKeyBudget.pure profile false world
      exact ⟨keys, size.trans (Nat.zero_le _), covers⟩

/-- A composed trace bound can be fed directly to verifier-side work
accounting, with stage choices depending on the actual handoff state. -/
theorem verifier_lifetime_le_stage_budget {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) (budget : ℕ)
    (covered : ∀ world, FieldKeyBudget profile (verify (run attacker world).run.1) world budget) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      (verifierPacket attacker verify offset world).run world} ≤ (budget : ENNReal) * rate := by
  classical
  exact verifier_lifetime_le_key_budget attacker verify dummy profile budget (fun world => Classical.choose (covered world))
    (fun world => (Classical.choose_spec (covered world)).2) (fun world => (Classical.choose_spec (covered world)).1)


/-- Calibrated weight of a complete stream key. -/
def fieldKeyRate_using (decode : Input → Option Request) (key : Input) : ENNReal :=
  (decode key).elim 0 (fun request => roleRate request.role)

def fieldKeyRate (profile : Digest) (key : Input) : ENNReal :=
  fieldKeyRate_using (decodeCalibratedFieldRequest profile) key

theorem roleCharge_le_keyRate_using {B : Type} (dummy : Digest) (decode : Input → Option Request)
    (packet : Packet (OracleProgram.Program B) B) (request : Request)
    (first : CausalStreamExposure.firstRead OracleProgramMachine.step packet = some request.key)
    (decoded : decode request.key = some request) :
    roleCharge OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode)) packet ≤
      fieldKeyRate_using decode request.key := by
  have chosen : verifierCandidateUsing decode packet = some request := by
    simp only [verifierCandidateUsing, first, Option.bind_some, decoded]
  by_cases mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key
  · rw [roleCharge, fromRequest_selected dummy OracleProgramMachine.step _ _ request chosen first mentioned]
    simp only [fieldKeyRate_using, decoded, Option.elim_some, Request.view, le_refl]
  · have noneSelected : selected OracleProgramMachine.step
        (fromRequest dummy (verifierCandidateUsing decode)) packet = none := by
      simp only [selected, fromRequest, first, chosen, Option.bind_eq_bind, Option.bind_some, mentioned,
        dite_false, Option.bind_none]
    simp [roleCharge, noneSelected]

theorem roleCharge_le_keyRate {B : Type} (dummy profile : Digest)
    (packet : Packet (OracleProgram.Program B) B) (request : Request)
    (first : CausalStreamExposure.firstRead OracleProgramMachine.step packet = some request.key)
    (decoded : decodeCalibratedFieldRequest profile request.key = some request) :
    roleCharge OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile)) packet ≤
      fieldKeyRate profile request.key :=
  roleCharge_le_keyRate_using dummy (decodeCalibratedFieldRequest profile) packet request first decoded

/-- A finite key cover bounds the weighted charge, with the exact role
assigned by the decoder and every first read charged at most once. -/
theorem verifier_roleCharge_le_keys_using {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy : Digest) (decode : Input → Option Request) (world : World) (keys : Finset Input)
    (covered : ∀ (request : Request) start values,
      decode request.key = some request →
      values ≠ [] →
      Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 →
      request.key ∈ keys) :
    (∑' offset, roleCharge OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode))
      (verifierPacket attacker verify offset world).run) ≤ ∑ key ∈ keys, fieldKeyRate_using decode key := by
  classical
  let positions := verifierPositions_using (run attacker) verify dummy decode world
  let key := verifierReadKey attacker verify world
  have outsideZero (offset : ℕ) (outside : offset ∉ positions) :
      roleCharge OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode))
        (verifierPacket attacker verify offset world).run = 0 := by
    apply le_antisymm _ zero_le
    have bound := roleCharge_le_charge OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode))
      (verifierPacket attacker verify offset world).run
    change _ ≤ charge OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode))
      ((run attacker world >>= fun value => OracleProgram.runPrefix offset (verify value) world).run) at bound
    rw [verifierCharge_eq_using, ite_eq_right outside] at bound
    exact bound
  rw [tsum_eq_sum (s := positions) outsideZero]
  calc
    _ ≤ ∑ offset ∈ positions, fieldKeyRate_using decode (key offset) := by
      apply Finset.sum_le_sum
      intro offset member
      obtain ⟨request, decoded, first, _⟩ := verifierPosition_read_using attacker verify dummy decode world offset member
      simpa only [key, verifierReadKey, first, Option.getD_some] using roleCharge_le_keyRate_using dummy decode _ request first decoded
    _ = ∑ input ∈ positions.image key, fieldKeyRate_using decode input :=
      (Finset.sum_image (verifierReadKey_injective_using attacker verify dummy decode world)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro input member
      obtain ⟨offset, inside, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨request, decoded, first, start, values, positive, observed⟩ :=
        verifierPosition_read_using attacker verify dummy decode world offset inside
      simpa only [key, verifierReadKey, first, Option.getD_some] using
        covered request start values decoded positive observed

theorem verifier_roleCharge_le_keys {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) (world : World) (keys : Finset Input)
    (covered : ∀ (request : Request) start values,
      decodeCalibratedFieldRequest profile request.key = some request →
      values ≠ [] →
      Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 →
      request.key ∈ keys) :
    (∑' offset, roleCharge OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      (verifierPacket attacker verify offset world).run) ≤ ∑ key ∈ keys, fieldKeyRate profile key :=
  verifier_roleCharge_le_keys_using attacker verify dummy (decodeCalibratedFieldRequest profile) world keys covered

/-- A pointwise role-weighted budget for the verifier's distinct keys
bounds its lifetime proximity event. -/
theorem verifier_lifetime_le_weighted_keys_using {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy : Digest) (decode : Input → Option Request) (budget : ENNReal) (keys : World → Finset Input)
    (covered : ∀ world (request : Request) start values,
      decode request.key = some request →
      values ≠ [] →
      Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 →
      request.key ∈ keys world)
    (bounded : ∀ world, (∑ key ∈ keys world, fieldKeyRate_using decode key) ≤ budget) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode))
      (verifierPacket attacker verify offset world).run world} ≤ budget := by
  apply (verifier_lifetime_le_roleCharge_using (OracleProgram.run_replay attacker) verify dummy decode).trans
  calc
    _ ≤ ∫⁻ _world, budget ∂law := lintegral_mono (fun world =>
      (verifier_roleCharge_le_keys_using attacker verify dummy decode world (keys world) (covered world)).trans (bounded world))
    _ = _ := by simp

theorem verifier_lifetime_le_weighted_keys {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) (budget : ENNReal) (keys : World → Finset Input)
    (covered : ∀ world (request : Request) start values,
      decodeCalibratedFieldRequest profile request.key = some request →
      values ≠ [] →
      Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 →
      request.key ∈ keys world)
    (bounded : ∀ world, (∑ key ∈ keys world, fieldKeyRate profile key) ≤ budget) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidate profile))
      (verifierPacket attacker verify offset world).run world} ≤ budget :=
  verifier_lifetime_le_weighted_keys_using attacker verify dummy (decodeCalibratedFieldRequest profile) budget keys covered bounded

/-- Bound both single and batch opening proximity events by the
weight of a finite cover of the verifier's distinct field keys. -/
theorem verifier_lifetime_le_opening_weighted_keys {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) (budget : ENNReal) (keys : World → Finset Input)
    (covered : ∀ world (request : Request) start values,
      decodeOpeningFieldRequest profile request.key = some request →
      values ≠ [] →
      Observation.output request.key start values ∈ (run (verify (run attacker world).run.1) world).run.2 →
      request.key ∈ keys world)
    (bounded : ∀ world, (∑ key ∈ keys world, fieldKeyRate_using (decodeOpeningFieldRequest profile) key) ≤ budget) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)))
      (verifierPacket attacker verify offset world).run world} ≤ budget :=
  verifier_lifetime_le_weighted_keys_using attacker verify dummy (decodeOpeningFieldRequest profile) budget keys covered bounded

theorem decodeOpeningFieldRequest_receipt (profile : Digest) (consumed : Input) :
    decodeOpeningFieldRequest profile (NativeReceiptPrefixView.key consumed) = none := by
  have rejected : TranscriptFrame.decodeAll (NativeReceiptPrefixView.key consumed) = none :=
    NativeTranscript.receipt_decode_rejected consumed
  simp only [decodeOpeningFieldRequest, decodeSingleFieldRequest, NativeBabyBearSingleFieldInput.parse,
    rejected, Option.bind_eq_bind, Option.bind_none, Option.orElse, decodeCalibratedFieldRequest_receipt]

theorem decodeOpeningFieldRequest_short_last (profile : Digest)
    (frames : List TranscriptFrame.Frame) (last : TranscriptFrame.Frame)
    (valid : ∀ entry ∈ frames ++ [last], TranscriptFrame.Valid entry)
    (short : last.message.length ≤ 16) :
    decodeOpeningFieldRequest profile (TranscriptFrame.encodeMany (frames ++ [last])) = none := by
  let input := TranscriptFrame.encodeMany (frames ++ [last])
  have rejected : NativeBabyBearSingleFieldInput.parse input = none := by
    cases attempt : NativeBabyBearSingleFieldInput.parse input with
    | none => rfl
    | some view =>
      obtain ⟨parsed, decoded, read⟩ := Option.bind_eq_some_iff.mp attempt
      change TranscriptFrame.decodeAll (TranscriptFrame.encodeMany (frames ++ [last])) = some parsed at decoded
      rw [TranscriptFrame.decodeAll_encodeMany _ valid] at decoded
      cases Option.some.inj decoded
      have same := (NativeBabyBearSingleFieldInput.readFrames_sound _ view read).1
      have heads := congrArg (fun xs : List TranscriptFrame.Frame => xs.head?.map (fun frame => frame.message.length)) same
      have length : last.message.length = 16 + 8 := by
        simpa only [NativeBabyBearSingleFieldInput.View.frames, NativeBabyBearSingleFieldInput.fieldFrame,
          List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.head?_cons,
          Option.map_some, Option.some.injEq, List.length_append, TranscriptFrame.littleEndian_length] using heads
      omega
  change decodeOpeningFieldRequest profile input = none
  simp only [decodeOpeningFieldRequest, decodeSingleFieldRequest, rejected, Option.bind_eq_bind,
    Option.bind_none, Option.orElse, input, decodeCalibratedFieldRequest_short_last profile frames last valid short]

theorem decodeOpeningFieldRequest_short_absorb (profile : Digest) (parent : NativeTranscript.Transcript)
    (framed : NativeTranscriptFraming.Framed parent) (last : TranscriptFrame.Frame)
    (lastValid : TranscriptFrame.Valid last) (short : last.message.length ≤ 16) :
    decodeOpeningFieldRequest profile (NativeTranscript.absorb parent last.kind last.label last.message).input =
      none := by
  obtain ⟨frames, encoded, valid⟩ := framed
  change decodeOpeningFieldRequest profile (parent.input ++ TranscriptFrame.encode last) = none
  rw [encoded, ← show TranscriptFrame.encodeMany (frames ++ [last]) =
      TranscriptFrame.encodeMany frames ++ TranscriptFrame.encode last by
    rw [SingleOpeningExposure.encodeMany_append]
    simp [TranscriptFrame.encodeMany]]
  exact decodeOpeningFieldRequest_short_last profile frames last
    (fun entry member => (List.mem_append.mp member).elim (valid entry)
      (fun final => (List.mem_singleton.mp final) ▸ lastValid)) short

/-- A framed stream read ending in any other label is outside the
opening-field decoder's two request families. -/
theorem decodeOpeningFieldRequest_other_last (profile : Digest)
    (frames : List TranscriptFrame.Frame) (last : TranscriptFrame.Frame)
    (valid : ∀ entry ∈ frames ++ [last], TranscriptFrame.Valid entry)
    (notSingle : last.label ≠ NativeBabyBearSingleFieldInput.label)
    (notBatch : last.label ≠ NativeTranscript.utf8 "mw batch random linear test") :
    decodeOpeningFieldRequest profile (TranscriptFrame.encodeMany (frames ++ [last])) = none := by
  let input := TranscriptFrame.encodeMany (frames ++ [last])
  have read : TranscriptFrame.decodeAll input = some (frames ++ [last]) :=
    TranscriptFrame.decodeAll_encodeMany _ valid
  have single : NativeBabyBearSingleFieldInput.parse input = none := by
    cases found : NativeBabyBearSingleFieldInput.parse input with
    | none => rfl
    | some view =>
      obtain ⟨parsed, decoded, selection⟩ := Option.bind_eq_some_iff.mp found
      change TranscriptFrame.decodeAll input = some parsed at decoded
      rw [read] at decoded
      cases Option.some.inj decoded
      have spelling := (NativeBabyBearSingleFieldInput.readFrames_sound _ view selection).1
      have labels := congrArg (fun entries : List TranscriptFrame.Frame =>
        entries.head?.map TranscriptFrame.Frame.label) spelling
      exact False.elim (notSingle (by simpa [NativeBabyBearSingleFieldInput.View.frames,
        NativeBabyBearSingleFieldInput.fieldFrame, List.reverse_append] using labels))
  have batch (role : Role) :
      decodeFieldRequest (roleGeometry role) role (roleGeometry_height role)
        (roleGeometry_supported role) (roleGeometry_positiveBlock role) profile input = none := by
    unfold decodeFieldRequest
    rw [read]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases ((frames ++ [last]).reverse.drop 3).head? with
    | none => rfl
    | some frame =>
      simp only [Option.bind_some]
      split
      · split
        · rename_i equal
          let parentFrames := ((frames ++ [last]).reverse.drop 3).reverse
          let suffix := NativeBabyBearBatchRoot.randomFrames (roleGeometry role)
          have encoded : TranscriptFrame.encodeMany (parentFrames ++ suffix) = input := by
            change (NativePrimeRequest.phase NativeFields.babyBearModulus
              ⟨TranscriptFrame.encodeMany parentFrames, profile⟩ .vector
              (NativeTranscript.utf8 "mw batch random linear test") (roleGeometry role).randomCount).pending.input =
                input at equal
            rw [← equal, SingleOpeningExposure.encodeMany_append]
            change _ = ((NativePrimeRequest.prepare
              ⟨TranscriptFrame.encodeMany parentFrames, profile⟩ .vector).input ++ _)
            rw [NativePrimeRequest.prepare_input]
            simp only [suffix, NativeBabyBearBatchRoot.randomFrames, TranscriptFrame.encodeMany,
              List.append_nil, List.append_assoc]
          have good (entry) (member : entry ∈ parentFrames ++ suffix) : TranscriptFrame.Valid entry := by
            rcases List.mem_append.mp member with earlier | later
            · apply valid entry
              have inDrop : entry ∈ (frames ++ [last]).reverse.drop 3 := by
                simpa only [parentFrames, List.mem_reverse] using earlier
              simpa only [List.mem_reverse] using List.mem_of_mem_drop inDrop
            · simp only [suffix, NativeBabyBearBatchRoot.randomFrames, List.mem_cons, List.not_mem_nil, or_false] at later
              rcases later with rfl | rfl | rfl
              · unfold TranscriptFrame.Valid
                decide +kernel
              · unfold TranscriptFrame.Valid
                decide +kernel
              · refine ⟨by
                  change (NativeTranscript.utf8 "mw batch random linear test").length < _
                  decide +kernel, ?_⟩
                simp only [List.length_append, TranscriptFrame.littleEndian_length]
                decide +kernel
          have spelling := TranscriptFrame.encodeMany_injective _ _ good valid encoded
          have labels := congrArg (fun entries : List TranscriptFrame.Frame =>
            entries.reverse.head?.map TranscriptFrame.Frame.label) spelling
          exact False.elim (notBatch (by
            simpa [suffix, NativeBabyBearBatchRoot.randomFrames, List.reverse_append] using labels.symm))
        · rfl
      · rfl
  change decodeOpeningFieldRequest profile input = none
  simp only [decodeOpeningFieldRequest, decodeSingleFieldRequest, single, Option.bind_eq_bind,
    Option.bind_none, Option.orElse, decodeCalibratedFieldRequest, read, Option.bind_some]
  cases (frames ++ [last]).reverse.head? with
  | none => rfl
  | some field =>
    simp only [Option.bind_some]
    cases NativeIndexInputView.readU64 (field.message.drop 16) with
    | none => rfl
    | some count =>
      simp only [Option.bind_some]
      cases roleForCount count with
      | none => rfl
      | some role => exact batch role

open NativeBabyBearSingleOpening (bindQuery bindResponses random queryBytes responsesCodec verifyResponses)

theorem singleResponses_output_key (g : NativeBrakedownParameters.Geometry) (width coefficientBlocks left : ℕ)
    (query : List (NativeBabyBearColumnChecks.QueryPair width)) (claim : NativeBabyBearColumnAuthentication.Row)
    (raw : NativeBabyBearSingleOpening.Responses) (randomValues : List NativeFieldRepresentation.BabyWord)
    (parent : NativeTranscript.Transcript) (count domain : NativeUsizeMessage.Usize)
    (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column) (world : World)
    (key : Input) (start : ℕ) (values : Input)
    (observed : Observation.output key start values ∈
      (run (verifyResponses g width coefficientBlocks left query claim raw randomValues parent count domain root columns) world).run.2) :
    key = NativePrequeryIndexLaw.requestInput (bindResponses parent raw) NativeGoldPcsColumns.label domain count := by
  unfold verifyResponses at observed
  dsimp only at observed
  split at observed
  · simp [pure_log] at observed
  simp only [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append] at observed
  rcases observed with sample | checked
  · exact index_output_key _ _ _ _ _ _ _ sample
  · split at checked
    · simp [pure_log] at checked
    · split at checked
      · simp [pure_log] at checked
      · simp only [OracleProgram.run_bind, ObservationReplay.run_bind, pure_log, List.append_nil] at checked
        exact False.elim (draws_no_output _ _ _ _ _ _ _ _ _ _ checked)

private theorem single_index_rejected (profile : Digest) (g : NativeBrakedownParameters.Geometry) (fuel : ℕ)
    (parent : NativeTranscript.Transcript) (context root : Digest) (query : NativeBabyBearColumnChecks.RawQuery)
    (claim : NativeBabyBearColumnAuthentication.Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parentFramed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responsesFit : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (count domain : NativeUsizeMessage.Usize) (world : World) (state : NativeFieldVector.State)
    (next : NativeTranscript.Transcript)
    (finished : (run (random g fuel (bindQuery parent context root query claim)) world).run.1 = .finished state next) :
    decodeOpeningFieldRequest profile (NativePrequeryIndexLaw.requestInput (bindResponses next raw)
      NativeGoldPcsColumns.label domain count) = none := by
  let bound := bindQuery parent context root query claim
  have boundFramed : NativeTranscriptFraming.Framed bound :=
    NativeTranscriptFraming.of_extension parentFramed
      (NativeBabyBearSingleOpening.bindQuery_extends parent context root query claim queryFits)
  have nextFramed := NativeTranscriptFraming.of_extension boundFramed
    (NativePrimeIndexExtension.prime_finished NativeFields.babyBearModulus fuel bound .vector
      NativeBabyBearSingleFieldInput.label g.randomCount world (by decide +kernel) state next finished)
  have responsesFramed := NativeTranscriptFraming.of_extension nextFramed
    (NativeBabyBearSingleOpening.bindResponses_extends next raw responsesFit)
  obtain ⟨frames, spelling, valid⟩ := NativeTranscriptFraming.of_extension responsesFramed
    (NativePrimeIndexExtension.index_prepare (bindResponses next raw) domain)
  let last : TranscriptFrame.Frame := ⟨2, NativeGoldPcsColumns.label, TranscriptFrame.littleEndian 8 (count.val * 8)⟩
  have short : last.message.length ≤ 16 := by
    change (TranscriptFrame.littleEndian 8 (count.val * 8)).length ≤ 16
    rw [TranscriptFrame.littleEndian_length]
    decide
  have lastValid : TranscriptFrame.Valid last := ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel,
    by change (TranscriptFrame.littleEndian 8 (count.val * 8)).length < _
       rw [TranscriptFrame.littleEndian_length]
       decide +kernel⟩
  have allValid : ∀ entry ∈ frames ++ [last], TranscriptFrame.Valid entry := by
    intro entry member
    rcases List.mem_append.mp member with old | added
    · exact valid entry old
    · simpa only [List.mem_singleton.mp added] using lastValid
  have key : NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count =
      TranscriptFrame.encodeMany (frames ++ [last]) := by
    change (NativeIndexRequest.prepare (bindResponses next raw) domain).input ++ TranscriptFrame.encode last = _
    rw [spelling, SingleOpeningExposure.encodeMany_append]
    simp only [TranscriptFrame.encodeMany, List.append_nil]
  rw [key, decodeOpeningFieldRequest_short_last profile frames last allValid short]


open NativeBabyBearColumnChecks (admitCode contextInput interpretPair)

theorem single_call_pending_key (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (query : NativeBabyBearColumnChecks.RawQuery) (claim : NativeBabyBearColumnAuthentication.Row)
    (raw : NativeBabyBearSingleOpening.Responses) (parent : NativeTranscript.Transcript)
    (root profile : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (parentFramed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responsesFit : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit) (world : World)
    (g : NativeBrakedownParameters.Geometry)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g) :
    ∀ (request : Request) start values, decodeOpeningFieldRequest profile request.key = some request →
      Observation.output request.key start values ∈
        (run (NativeBabyBearSingleOpening.verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2 →
      request.key = (NativePrimeRequest.phase NativeFields.babyBearModulus
        (bindQuery parent (InputIndexedOracle.sha512 world (contextInput parameters)) root query claim) .vector
        NativeBabyBearSingleFieldInput.label g.randomCount).pending.input := by
  intro request start values decoded observed
  by_cases admitted : admitCode parameters.code = true
  ·
    let context := InputIndexedOracle.sha512 world (contextInput parameters)
    let bound := bindQuery parent context root query claim
    let collector := random g fuel bound
    let key := (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input
    change request.key = key
    have fieldOnly (sampled : Observation.output request.key start values ∈ (run collector world).run.2) :
        request.key = key := by
      have location := NativeFieldObservationScope.request_output_key NativeFields.babyBearModulus fuel
        (NativePrimeRequest.prepare bound .vector) NativeBabyBearSingleFieldInput.label g.randomCount.val
        world request.key values start sampled
      rcases location with field | ⟨consumed, receipt⟩
      · exact field
      · rw [show request.key = NativeReceiptPrefixView.key consumed from receipt, decodeOpeningFieldRequest_receipt] at decoded
        contradiction
    by_cases sized : (NativeBabyBearSingleOpening.dimensions g parameters.width.val parameters.queries.val raw columns &&
        decide (query.val.length = parameters.numVariables.val ∧ claim.val.length = parameters.width.val)) = true
    · cases parsed : query.val.mapM (interpretPair parameters.width.val) with
      | none =>
        simp only [NativeBabyBearSingleOpening.verifyFromParameters, ite_eq_left admitted, built, ite_eq_left sized,
          parsed, pure_log, List.not_mem_nil] at observed
      | some checked =>
        simp only [NativeBabyBearSingleOpening.verifyFromParameters, ite_eq_left admitted, built, ite_eq_left sized,
          parsed, run, OracleProgram.run_bind, ObservationReplay.hash, ObservationReplay.run_bind,
          WriterT.run_mk, List.singleton_append, List.mem_cons, reduceCtorEq, false_or] at observed
        change Observation.output request.key start values ∈ (run collector world).run.2 ++
          (run (match (run collector world).run.1 with
            | .suspended _ => .pure false
            | .finished state next =>
              verifyResponses g parameters.width.val parameters.code.messageBlocks.val parameters.leftVariables.val
                checked claim raw (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
                next parameters.queries parameters.code.blocks root columns) world).run.2 at observed
        cases finished : (run collector world).run.1 with
        | suspended state =>
          apply fieldOnly
          simpa only [finished, pure_log, List.append_nil] using observed
        | finished state next =>
          rw [finished, List.mem_append] at observed
          rcases observed with field | later
          · exact fieldOnly field
          · have index := singleResponses_output_key g _ _ _ checked claim raw _ next parameters.queries
                parameters.code.blocks root columns world request.key start values later
            rw [index, single_index_rejected profile g fuel parent context root query claim raw parentFramed
              queryFits responsesFit parameters.queries parameters.code.blocks world state next finished] at decoded
            contradiction
    · simp only [NativeBabyBearSingleOpening.verifyFromParameters, ite_eq_left admitted, built, ite_eq_right sized,
        pure_log, List.not_mem_nil] at observed
  · simp only [NativeBabyBearSingleOpening.verifyFromParameters, ite_eq_right admitted, pure_log, List.not_mem_nil] at observed

/-- A native single opening contributes at most one key recognized by the
mixed decoder, including on rejection and finite collector suspension. -/
theorem single_call_field_key (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (query : NativeBabyBearColumnChecks.RawQuery) (claim : NativeBabyBearColumnAuthentication.Row)
    (raw : NativeBabyBearSingleOpening.Responses) (parent : NativeTranscript.Transcript)
    (root profile : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (parentFramed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responsesFit : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit) (world : World) :
    ∃ key, ∀ (request : Request) start values, decodeOpeningFieldRequest profile request.key = some request →
      Observation.output request.key start values ∈
        (run (NativeBabyBearSingleOpening.verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2 →
      request.key = key := by
  cases built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
  | none =>
    refine ⟨[], ?_⟩
    intro request start values _ observed
    by_cases admitted : admitCode parameters.code = true
    · simp only [NativeBabyBearSingleOpening.verifyFromParameters, ite_eq_left admitted, built, pure_log,
        List.not_mem_nil] at observed
    · simp only [NativeBabyBearSingleOpening.verifyFromParameters, ite_eq_right admitted, pure_log, List.not_mem_nil] at observed
  | some g =>
    exact ⟨_, single_call_pending_key parameters fuel query claim raw parent root profile columns parentFramed
      queryFits responsesFit world g built⟩

/-- The single-opening parser's unsigned wire view preserves the native
BabyBear query and claim bytes, including Montgomery representatives. -/
def singleWireView (role : Role) (context root : Digest) (query : NativeBabyBearColumnChecks.RawQuery)
    (claim : NativeBabyBearColumnAuthentication.Row) (before : List TranscriptFrame.Frame) :
    NativeBabyBearSingleFieldInput.View :=
  ⟨before, ⟨context, root, NativeBabyBearBatchRoot.wireQuery query, NativeBabyBearBatchRoot.wireRow claim⟩,
    (roleGeometry role).randomCount⟩

theorem single_queryBytes_wire (root : Digest) (query : NativeBabyBearColumnChecks.RawQuery)
    (claim : NativeBabyBearColumnAuthentication.Row) :
    queryBytes root query claim =
      NativeGoldPcsWire.opening root (NativeBabyBearBatchRoot.wireQuery query) (NativeBabyBearBatchRoot.wireRow claim) := by
  rw [NativeGoldPcsWire.opening_encode, NativeBabyBearBatchRoot.wireQuery_encode,
    NativeBabyBearBatchRoot.wireRow_encode]
  rfl

theorem singleWireView_frames_valid (role : Role) (context root : Digest)
    (query : NativeBabyBearColumnChecks.RawQuery) (claim : NativeBabyBearColumnAuthentication.Row)
    (before : List TranscriptFrame.Frame) (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit) :
    ∀ entry ∈ (singleWireView role context root query claim before).frames, TranscriptFrame.Valid entry := by
  intro entry member
  change entry ∈ before ++ _ at member
  rcases List.mem_append.mp member with old | added
  · exact validBefore entry old
  simp only [List.mem_cons, List.not_mem_nil, or_false] at added
  rcases added with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by change (NativeTranscript.utf8 "mw brakedown row-code v2").length < _; decide +kernel, ?_⟩
    change (List.ofFn context).length < TranscriptFrame.lengthLimit
    rw [List.length_ofFn]
    decide +kernel
  · refine ⟨by change (NativeTranscript.utf8 "mw commitment and query").length < _; decide +kernel, ?_⟩
    rw [single_queryBytes_wire] at queryFits
    exact queryFits
  · unfold TranscriptFrame.Valid
    decide +kernel
  · unfold TranscriptFrame.Valid
    decide +kernel
  · refine ⟨by change NativeBabyBearSingleFieldInput.label.length < _; decide +kernel, ?_⟩
    change (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
      TranscriptFrame.littleEndian 8 (roleGeometry role).randomCount.val).length < TranscriptFrame.lengthLimit
    rw [List.length_append, TranscriptFrame.littleEndian_length, TranscriptFrame.littleEndian_length]
    decide +kernel

/-- An actual single-opening request with calibrated geometry decodes
at the intended role and can be charged at that role's rate. -/
theorem single_call_fieldKeyRate (role : Role) (context root : Digest)
    (query : NativeBabyBearColumnChecks.RawQuery) (claim : NativeBabyBearColumnAuthentication.Row)
    (parent : NativeTranscript.Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit) :
    let bound := bindQuery parent context root query claim
    let key := (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
      NativeBabyBearSingleFieldInput.label (roleGeometry role).randomCount).pending.input
    fieldKeyRate_using (decodeOpeningFieldRequest parent.profile) key = roleRate role := by
  intro bound key
  let parsed := singleWireView role context root query claim before
  let request := singleRequest parent.profile parsed role
  have parentEq : (⟨TranscriptFrame.encodeMany before, parent.profile⟩ : NativeTranscript.Transcript) = parent := by
    cases parent
    simp_all
  have boundEq : request.parent = bound := by
    change NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany before, parent.profile⟩ context root
      (NativeBabyBearBatchRoot.wireQuery query) (NativeBabyBearBatchRoot.wireRow claim) = bound
    rw [parentEq]
    simp only [NativeGoldPcsBinding.appendBound, ← single_queryBytes_wire, bindQuery, bound]
  have actual : request.key = key := by
    change (NativePrimeRequest.phase NativeFields.babyBearModulus request.parent .vector
      NativeBabyBearSingleFieldInput.label (roleGeometry role).randomCount).pending.input =
      (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
        NativeBabyBearSingleFieldInput.label (roleGeometry role).randomCount).pending.input
    rw [boundEq]
  have positive : 0 < parsed.count.val := by
    change 0 < (roleGeometry role).randomCount.val
    cases role <;> decide +kernel
  have decoded := decodeOpeningFieldRequest_single parent.profile parsed role rfl positive
    (singleWireView_frames_valid role context root query claim before validBefore queryFits)
  change decodeOpeningFieldRequest parent.profile request.key = some request at decoded
  simpa only [← actual, fieldKeyRate_using, decoded, Option.elim_some] using
    (show roleRate request.role = roleRate role from rfl)


/-- A weight budget for the actual keys of a native verifier stage. -/
def OpeningKeyBudget {A : Type} (profile : Digest) (program : OracleProgram.Program A)
    (world : World) (budget : ENNReal) : Prop :=
  ∃ keys : Finset Input,
    (∑ key ∈ keys, fieldKeyRate_using (decodeOpeningFieldRequest profile) key) ≤ budget ∧
    ∀ (request : Request) start values, decodeOpeningFieldRequest profile request.key = some request →
      values ≠ [] → Observation.output request.key start values ∈ (run program world).run.2 → request.key ∈ keys

theorem OpeningKeyBudget.pure {A : Type} (profile : Digest) (value : A) (world : World) (budget : ENNReal) :
    OpeningKeyBudget profile (.pure value) world budget := by
  refine ⟨∅, by simp, ?_⟩
  intro request start values _ _ observed
  rw [pure_log] at observed
  cases observed

theorem OpeningKeyBudget.bind {A B : Type} (profile : Digest) (world : World)
    (first : OracleProgram.Program A) (next : A → OracleProgram.Program B) (left right : ENNReal)
    (firstBudget : OpeningKeyBudget profile first world left)
    (nextBudget : OpeningKeyBudget profile (next (run first world).run.1) world right) :
    OpeningKeyBudget profile (OracleProgram.bind first next) world (left + right) := by
  classical
  obtain ⟨firstKeys, firstWeight, firstCovered⟩ := firstBudget
  obtain ⟨nextKeys, nextWeight, nextCovered⟩ := nextBudget
  let price := fieldKeyRate_using (decodeOpeningFieldRequest profile)
  have firstOnly : firstKeys \ nextKeys ⊆ firstKeys := Finset.sdiff_subset
  have partition : Disjoint (firstKeys \ nextKeys) nextKeys :=
    Finset.disjoint_left.mpr (fun _ onlyFirst present => (Finset.mem_sdiff.mp onlyFirst).2 present)
  have union : (firstKeys \ nextKeys) ∪ nextKeys = firstKeys ∪ nextKeys := Finset.sdiff_union_self_eq_union
  have weight : (∑ key ∈ firstKeys ∪ nextKeys, price key) ≤ left + right := by
    rw [← union, Finset.sum_union partition]
    exact add_le_add ((Finset.sum_le_sum_of_subset firstOnly).trans firstWeight) nextWeight
  refine ⟨firstKeys ∪ nextKeys, weight, ?_⟩
  intro request start values decoded positive observed
  rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append] at observed
  rcases observed with old | new
  · exact Finset.mem_union.mpr (Or.inl (firstCovered request start values decoded positive old))
  · exact Finset.mem_union.mpr (Or.inr (nextCovered request start values decoded positive new))

theorem decodeOpeningFieldRequest_other_field (profile : Digest) (parent : NativeTranscript.Transcript)
    (framed : NativeTranscriptFraming.Framed parent) (label : Input)
    (fits : label.length < TranscriptFrame.lengthLimit)
    (notSingle : label ≠ NativeBabyBearSingleFieldInput.label)
    (notBatch : label ≠ NativeTranscript.utf8 "mw batch random linear test") (prime count : ℕ) :
    decodeOpeningFieldRequest profile (NativeTranscript.beginField parent label prime count).run.1.pending.input =
      none := by
  obtain ⟨frames, encoded, valid⟩ := framed
  let last : TranscriptFrame.Frame :=
    ⟨4, label, TranscriptFrame.littleEndian 16 prime ++ TranscriptFrame.littleEndian 8 count⟩
  have validLast : TranscriptFrame.Valid last := by
    refine ⟨fits, ?_⟩
    change (TranscriptFrame.littleEndian 16 prime ++ TranscriptFrame.littleEndian 8 count).length < _
    simp only [List.length_append, TranscriptFrame.littleEndian_length]
    decide
  change decodeOpeningFieldRequest profile (parent.input ++ TranscriptFrame.encode last) = none
  rw [encoded, ← show TranscriptFrame.encodeMany (frames ++ [last]) =
      TranscriptFrame.encodeMany frames ++ TranscriptFrame.encode last by
    rw [SingleOpeningExposure.encodeMany_append]
    simp [TranscriptFrame.encodeMany]]
  exact decodeOpeningFieldRequest_other_last profile frames last
    (fun entry member => (List.mem_append.mp member).elim (valid entry)
      (fun final => (List.mem_singleton.mp final) ▸ validLast)) notSingle notBatch

/-- A native prime request with a distinct protocol label contributes
zero opening-field charge, including on a suspended collector. -/
theorem OpeningKeyBudget.otherField (profile : Digest) (prime fuel : ℕ)
    (parent : NativeTranscript.Transcript) (mode : TypedFieldRequest.Kind)
    (label : Input) (count : NativeUsizeMessage.Usize)
    (fits : label.length < TranscriptFrame.lengthLimit)
    (notSingle : label ≠ NativeBabyBearSingleFieldInput.label)
    (notBatch : label ≠ NativeTranscript.utf8 "mw batch random linear test")
    (world : World) (framed : NativeTranscriptFraming.Framed (NativePrimeRequest.prepare parent mode)) :
    OpeningKeyBudget profile (NativePrimeRequest.request prime fuel parent mode label count) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro request offset raw parsed _ observed
  rw [NativePrimeRequest.request_eq_collector] at observed
  rcases NativeFieldObservationScope.request_output_key _ _ _ _ _ world request.key raw offset observed with
    pending | ⟨consumed, receipt⟩
  · rw [pending, decodeOpeningFieldRequest_other_field profile _ framed label fits notSingle notBatch] at parsed
    cases parsed
  · rw [show request.key = NativeReceiptPrefixView.key consumed from receipt,
      decodeOpeningFieldRequest_receipt] at parsed
    cases parsed

theorem OpeningKeyBudget.fieldDrive (profile : Digest) (prime fuel : ℕ)
    (state : NativeFieldVector.State) (world : World)
    (pending : decodeOpeningFieldRequest profile state.phase.pending.input = none) :
    OpeningKeyBudget profile (NativeFieldVector.drive prime fuel state) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro request offset raw parsed _ observed
  rw [NativeFieldVector.run_drive, NativeFieldVector.driveExecute, List.mem_append] at observed
  rcases observed with trial | receipt
  · obtain ⟨_, _, same⟩ := NativeFieldObservationScope.execute_only prime fuel state world _ trial
    rw [(NativeTranscript.Observation.output.inj same).1, pending] at parsed
    cases parsed
  · unfold NativeFieldVector.finishExecute at receipt
    split at receipt
    · simp only [NativeTranscript.finishField, NativeTranscript.receipt, ObservationReplay.run_bind,
        NativeTranscript.query, WriterT.run_mk, CanonicalTranscriptSampler.run_pure, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at receipt
      rcases receipt with impossible | receipt
      · cases impossible
      · rw [show request.key = NativeReceiptPrefixView.key
            (NativeFieldVector.execute prime fuel state world).1.phase.consumed from
          (NativeTranscript.Observation.output.inj receipt).1, decodeOpeningFieldRequest_receipt] at parsed
        cases parsed
    · cases receipt

/-- Each calibrated native batch contributes only its random field request.
Receipt and index outputs carry no field charge. -/
theorem OpeningKeyBudget.batch (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (role : Role)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry role))
    (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : NativeTranscript.Transcript)
    (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (parentFramed : NativeTranscriptFraming.Framed parent)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length <
      TranscriptFrame.lengthLimit) (world : World) :
    OpeningKeyBudget parent.profile
      (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world (roleRate role) := by
  obtain ⟨before, encoded, validBefore⟩ := parentFramed
  let context := InputIndexedOracle.sha512 world (contextInput parameters)
  let request : Request := ⟨roleGeometry role, role, roleGeometry_height role, roleGeometry_supported role,
    roleGeometry_positiveBlock role, NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims,
    context, root, NativeTranscript.utf8 "mw batch random linear test"⟩
  have framesValid (entry) (member : entry ∈ before ++ NativeBabyBearBatchRoot.frame context root queries claims ::
      NativeBabyBearBatchRoot.randomFrames (roleGeometry role)) : TranscriptFrame.Valid entry :=
    NativeBabyBearBatchRoot.receiptIndexFrames_valid (roleGeometry role) context root queries claims before
      validBefore (batchFits context) raw responseFits parameters.code.blocks parameters.queries world []
      entry (List.mem_append_left _ member)
  have decoded : decodeOpeningFieldRequest parent.profile request.key = some request :=
    decodeOpeningFieldRequest_batch role context root queries claims parent before encoded framesValid
  refine ⟨{request.key}, ?_, ?_⟩
  · simp only [Finset.sum_singleton, fieldKeyRate_using, decoded, Option.elim_some, request, le_refl]
  · intro candidate start values parsed _ observed
    exact Finset.mem_singleton.mpr
      (call_field_key_using parameters fuel queries claims raw parent root columns before encoded validBefore
        batchFits responseFits world (roleGeometry role) built (decodeOpeningFieldRequest parent.profile)
        (decodeOpeningFieldRequest_receipt parent.profile) (decodeOpeningFieldRequest_short_last parent.profile)
        candidate start values parsed observed)

theorem OpeningKeyBudget.single (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (role : Role)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry role))
    (query : NativeBabyBearColumnChecks.RawQuery) (claim : NativeBabyBearColumnAuthentication.Row)
    (raw : NativeBabyBearSingleOpening.Responses) (parent : NativeTranscript.Transcript)
    (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (parentFramed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responsesFit : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit) (world : World) :
    OpeningKeyBudget parent.profile
      (NativeBabyBearSingleOpening.verifyFromParameters parameters fuel query claim raw parent root columns)
      world (roleRate role) := by
  obtain ⟨before, encoded, validBefore⟩ := parentFramed
  let context := InputIndexedOracle.sha512 world (contextInput parameters)
  let bound := bindQuery parent context root query claim
  let key := (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
    NativeBabyBearSingleFieldInput.label (roleGeometry role).randomCount).pending.input
  refine ⟨{key}, ?_, ?_⟩
  · rw [Finset.sum_singleton]
    exact (single_call_fieldKeyRate role context root query claim parent before encoded validBefore queryFits).le
  · intro request start values decoded _ observed
    apply Finset.mem_singleton.mpr
    exact single_call_pending_key parameters fuel query claim raw parent root parent.profile columns
      ⟨before, encoded, validBefore⟩ queryFits responsesFit world _ built request start values decoded observed

/-- A sequence of native stages that stops on rejection charges only
actual keys, with its total bounded by the scheduled role rates. -/
theorem OpeningKeyBudget.verifySequence (profile : Digest) (world : World)
    (stages : List (OracleProgram.Program Bool × ENNReal))
    (covered : ∀ stage ∈ stages, OpeningKeyBudget profile stage.1 world stage.2) :
    OpeningKeyBudget profile
      (stages.foldr (fun stage tail =>
        OracleProgram.bind stage.1 fun accepted => if accepted then tail else .pure false) (.pure true))
      world (stages.map Prod.snd).sum := by
  induction stages with
  | nil => exact OpeningKeyBudget.pure profile true world 0
  | cons stage later ih =>
    let tail := later.foldr (fun stage rest =>
      OracleProgram.bind stage.1 fun accepted => if accepted then rest else .pure false) (.pure true)
    apply OpeningKeyBudget.bind profile world stage.1 (fun accepted => if accepted then tail else .pure false)
      stage.2 (later.map Prod.snd).sum (covered stage List.mem_cons_self)
    split
    · exact ih (fun item present => covered item (List.mem_cons_of_mem _ present))
    · exact OpeningKeyBudget.pure profile false world _

theorem verifier_lifetime_le_opening_stage_budget {A B : Type} (attacker : OracleProgram.Program A)
    (verify : A → OracleProgram.Program B) (dummy profile : Digest) (budget : ENNReal)
    (covered : ∀ world, OpeningKeyBudget profile (verify (run attacker world).run.1) world budget) :
    law {world | ∃ offset, event dummy OracleProgramMachine.step
      (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)))
      (verifierPacket attacker verify offset world).run world} ≤ budget := by
  classical
  exact verifier_lifetime_le_opening_weighted_keys attacker verify dummy profile budget
    (fun world => Classical.choose (covered world))
    (fun world => (Classical.choose_spec (covered world)).2)
    (fun world => (Classical.choose_spec (covered world)).1)


/-- A selected field event in the composed trace is either charged to its
attacker instruction or covered by the verifier's weighted budget. -/
theorem composed_opening_lifetime_le_work_add_budget {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → OracleProgram.Program B)
    (dummy profile : Digest) (budget : ENNReal)
    (covered : ∀ world, OpeningKeyBudget profile
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world budget) :
    let attacker := take code publicData fuel (initialise code privateData)
    let composed := OracleProgram.bind attacker verify
    law {world | ∃ position, event dummy OracleProgramMachine.step
      (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)))
      (OracleProgram.runPrefix position composed world).run world} ≤
      rate * ClosedByteMachineWork.expectedWork code publicData privateData + budget := by
  intro attacker composed
  let decode := decodeOpeningFieldRequest profile
  let early := {world | ∃ handoff request,
    decode request.key = some request ∧
    CausalStreamExposure.seen (history code publicData privateData handoff world).run.2 request.key = true ∧
    ∃ first : ProgramFirstStreamRead.First
      (OracleProgram.bind (take code publicData handoff (initialise code privateData)) verify) world request.key,
    ∃ mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key,
      let log := (OracleProgram.runPrefix first.position
        (OracleProgram.bind (take code publicData handoff (initialise code privateData)) verify) world).run.2
      let view := request.view dummy log mentioned
      view.far dummy ∧ view.proximity dummy world}
  let late := {world | ∃ offset, event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode))
    (verifierPacket attacker verify offset world).run world}
  refine (measure_mono (t := early ∪ late) ?_).trans ((measure_union_le _ _).trans ?_)
  · rintro world ⟨position, found⟩
    let old := (OracleProgram.runPrefix position composed world).run
    by_cases prior : position < (run attacker world).run.2.length
    · apply Set.mem_union_left
      change (match selected OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode)) old with
        | none => False
        | some view => view.far dummy ∧ view.proximity dummy world) at found
      cases selectedView : selected OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing decode)) old with
      | none => simp only [selectedView] at found
      | some view =>
        rw [selectedView] at found
        obtain ⟨key, firstRead, choice⟩ := Option.bind_eq_some_iff.mp selectedView
        obtain ⟨made, selectedRequest, checked⟩ := Option.bind_eq_some_iff.mp choice
        split at checked
        · cases Option.some.inj checked
          obtain ⟨request, parsed, built⟩ := Option.bind_eq_some_iff.mp selectedRequest
          split at built
          · rename_i mentioned
            cases Option.some.inj built
            have decoded : decode key = some request := by
              unfold verifierCandidateUsing at parsed
              rwa [firstRead, Option.bind_some] at parsed
            have keyEq : key = request.key := by assumption
            have actual := firstRead
            rw [keyEq] at actual
            obtain ⟨first, atPosition⟩ := ProgramStreamReadCoverage.first composed world position request.key actual
            have output := first.outputAt
            rw [atPosition] at output
            change ((run (OracleProgram.bind attacker verify) world).run.2)[position]? = _ at output
            rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.getElem?_append_left prior] at output
            have touched : CausalStreamExposure.seen (run attacker world).run.2 request.key = true := by
              apply List.any_eq_true.mpr
              refine ⟨_, List.mem_of_getElem? output, ?_⟩
              simpa only [CausalStreamExposure.touches, decide_eq_true_eq, true_and,
                InputIndexedOracle.bytes_length] using first.positive
            refine ⟨fuel, request, keyEq ▸ decoded, ?_, first, mentioned, ?_⟩
            · simpa only [history_run, packet, attacker] using touched
            · rw [atPosition]
              exact found
          · contradiction
        · contradiction
    · apply Set.mem_union_right
      refine ⟨position - (run attacker world).run.2.length, ?_⟩
      rw [verifierPacket_eq_prefix, Nat.add_sub_of_le (Nat.le_of_not_gt prior)]
      exact found
  · exact add_le_add (handoff_lifetime_le_work code publicData privateData verify dummy decode)
      (verifier_lifetime_le_opening_stage_budget attacker verify dummy profile budget covered)

/-- Returning the updated transcript preserves the exact weighted key
budget of the Boolean single-opening verifier. -/
theorem OpeningKeyBudget.singleTranscript (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (role : Role)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry role))
    (query : NativeBabyBearColumnChecks.RawQuery) (claim : NativeBabyBearColumnAuthentication.Row)
    (raw : NativeBabyBearSingleOpening.Responses) (parent : NativeTranscript.Transcript)
    (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (parentFramed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responsesFit : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit) (world : World) :
    OpeningKeyBudget parent.profile
      (NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel query claim raw parent root columns)
      world (roleRate role) := by
  obtain ⟨keys, price, covers⟩ := OpeningKeyBudget.single parameters fuel role built query claim raw parent root columns
    parentFramed queryFits responsesFit world
  refine ⟨keys, price, ?_⟩
  intro request start values decoded positive observed
  apply covers request start values decoded positive
  rw [NativeBabyBearSingleOpening.verifyFromParametersTranscript_run]
  exact observed


/-- A native helper loop follows the transcript returned by each call.
The budget accounts for every call reached, including a rejecting call. -/
theorem OpeningKeyBudget.helperLoop (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (role : Role)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry role))
    (query : NativeBabyBearColumnChecks.RawQuery) (items : List NativeBabyBearSingleOpening.HelperOpening)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (parent : NativeTranscript.Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    OpeningKeyBudget parent.profile (NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query items parent)
      world ((items.length : ENNReal) * roleRate role) := by
  induction items generalizing parent with
  | nil => exact OpeningKeyBudget.pure parent.profile (some parent) world _
  | cons item rest ih =>
    let first := NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel query item.claim
      item.responses parent item.root item.columns
    let tail : Option NativeTranscript.Transcript → OracleProgram.Program (Option NativeTranscript.Transcript)
      | none => .pure none
      | some next => NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query rest next
    obtain ⟨queryFit, responseFit⟩ := fits item List.mem_cons_self
    have headBudget := OpeningKeyBudget.singleTranscript parameters fuel role built query item.claim item.responses parent
      item.root item.columns framed queryFit responseFit world
    have tailBudget : OpeningKeyBudget parent.profile (tail (run first world).run.1) world
        ((rest.length : ENNReal) * roleRate role) := by
      cases result : (run first world).run.1 with
      | none => exact OpeningKeyBudget.pure parent.profile none world _
      | some next =>
        have extended := NativeBabyBearSingleOpening.verifyFromParametersTranscript_extends parameters fuel query
          item.claim item.responses parent item.root item.columns world next queryFit responseFit result
        have nextFramed := NativeTranscriptFraming.of_extension framed extended
        obtain ⟨_, _, _, profile⟩ := extended
        have covered := ih (fun part present => fits part (List.mem_cons_of_mem _ present)) next nextFramed
        rw [profile] at covered
        exact covered
    have budget := OpeningKeyBudget.bind parent.profile world first tail (roleRate role)
      ((rest.length : ENNReal) * roleRate role) headBudget tailBudget
    change OpeningKeyBudget parent.profile (OracleProgram.bind first tail) world (((item :: rest).length : ENNReal) * roleRate role)
    simpa only [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm] using budget


/-- The helper phase's verifier budget is determined by the sum of the
original lookup repetitions. A malformed proof cannot increase it. -/
theorem OpeningKeyBudget.sharedHelpers (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ)
    (role : Role)
    (geometry : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry role))
    (query : NativeBabyBearColumnChecks.RawQuery) (repetitions : List ℕ) (roots : List Digest)
    (claims : List NativeBabyBearColumnAuthentication.Row)
    (openings : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (fits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (parent : NativeTranscript.Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    OpeningKeyBudget parent.profile
      (NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims openings parent)
      world ((repetitions.sum : ENNReal) * roleRate role) := by
  unfold NativeBabyBearSingleOpening.verifySharedHelpers
  split
  · exact OpeningKeyBudget.pure parent.profile none world _
  next items built =>
    rw [← NativeBabyBearSingleOpening.checkedHelperItems_count repetitions roots claims openings items built]
    exact OpeningKeyBudget.helperLoop parameters fuel role geometry query items (fits items built) parent framed world


/-- The representative 8-bit blind radix and 5-bit key-switch radix use
four and seven limbs for the BabyBear characteristic. -/
theorem representative_helper_digits :
    NativeGoldPbsDigits.loop (2^8) (by decide) (NativeFields.babyBearModulus - 1) = 4 ∧
    NativeGoldPbsDigits.loop (2^5) (by decide) (NativeFields.babyBearModulus - 1) = 7 := by
  decide +kernel

/-- Two blind halves and one final key-switch lookup, with one repetition
per limb, fit this proximity allocation. This is a rate calculation for
those helper phases, independently of the rest of the verifier. -/
theorem representative_helper_rate :
    (8 : ENNReal) * roleRate .helper + (7 : ENNReal) * roleRate .finalHelper ≤ (1 : ENNReal)/2^133 := by
  have bound : (8 : NNReal) * (1/2^137) + (7 : NNReal) * (1/2^157) ≤ (1 : NNReal)/2^133 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have two : (2 : NNReal) ≠ 0 := by norm_num
  have lifted := ENNReal.coe_le_coe.mpr bound
  simpa only [roleRate, NativeBabyBearBatchRandomLaw.proximityBits, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_div (pow_ne_zero 137 two), ENNReal.coe_div (pow_ne_zero 157 two),
    ENNReal.coe_div (pow_ne_zero 133 two), ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat] using lifted


end
end FormalProof4FHE.HasteBoots.ClosedByteMachineBabyBearFieldWork
