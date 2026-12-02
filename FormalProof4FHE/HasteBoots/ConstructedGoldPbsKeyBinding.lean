module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetup
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsOpeningWork
@[expose] public section

/-! Binding of the switching-key sources of the calibrated native Goldilocks
PBS verifier to an honestly committed reference key.

Claimed: for a rectangular view of an accepted single opening in a truthful
history that contains the honest commitment of a block-encoded table under
the opened root, the table decoded at any radius below half the code distance
is the committed table, or the history is root-family `Bad`
(`table_committed`); hence, under `switchingCommitted`, the decoded key
sources of all thirteen levels are the transforms of the reference key rows,
or the history is `Bad` (`keyRows_committed`), i.e. `WrongKeyRows` implies
`Bad` (`wrongKeyRows_bad`).

Not claimed: any statement for the bootstrapping-key roots, for which the
blind-rotation residual has no source view; any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsKeyBinding
open ConstructedGoldPbsSetup (Encodes commitment Hashed KeyCommitment switchingCommitted payload_or_bad)
open ConstructedGoldPbsExperiment (publicFields)
open ConstructedGoldPbsIncrementSplit (halves Factor Factors keyRows WrongKeyRows key_source standard_digits)
open ConstructedGoldClassicalStandardEntry (original program)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeMerkleShapeFamily (height)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored logSize)
open NativeLookupRequestWire (Row)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

theorem commitment_cast (world : World) {first second : ℕ} (same : first = second) (payload : Fin (2^second) → Row) :
    commitment world (fun position : Fin (2^first) => payload (Fin.cast (by rw [same]) position)) = commitment world payload := by
  subst same
  rfl

theorem hashed_cast (world : World) (history : List Observation) {first second : ℕ} (same : first = second)
    (payload : Fin (2^second) → Row) (hashed : Hashed world history payload) :
    Hashed world history (fun position : Fin (2^first) => payload (Fin.cast (by rw [same]) position)) := by
  subst same
  exact hashed

theorem halves_reindex (n : ℕ) {first second width : ℕ} (equal : first = second)
    (table : MatrixFold.Cube second → Fin width → Goldilocks) :
    halves n (QueryReindex.source equal table) = halves n table := by
  subst equal
  rfl

/-- The table decoded from the source frozen under an honestly committed
root is the committed table, in the flat reading, or the history is `Bad`. -/
theorem table_committed (dummy : Digest) (ctx : Context) (world : World) (work : Prepared) (history : List Observation)
    (origin : CacheBackedSingleOpening.Origin ctx)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (truthful : ObservationReplay.Agrees world history) (parameters : Parameters Stored) (same : ctx.parameters = parameters)
    (decoder : ℕ) (margin : 2*decoder < 2^logSize parameters.code-parameters.code.messageBlocks.val+1)
    (table : Fin (2^parameters.leftVariables.val) → Fin parameters.code.messageLength.val → Fin parameters.width.val → Goldilocks)
    (payload : Fin (2^logSize parameters.code) → Row) (encoded : Encodes parameters table payload)
    (root : ctx.root = commitment world payload) (hashed : Hashed world history payload) (n : ℕ) :
    (∃ length : parameters.code.messageLength.val = 2^(parameters.numVariables.val-parameters.leftVariables.val),
      halves n (NativeGoldSingleSourceMeaning.View.cube view decoder) =
        halves n (QueryRectangularNativeMeaning.source parameters
          (parameters.numVariables.val-parameters.leftVariables.val) length table)) ∨
      NativeRootFamilyLifetime.Bad dummy history := by
  classical
  subst same
  by_cases bad : NativeRootFamilyLifetime.Bad dummy history
  · exact Or.inr bad
  left
  have dims := SingleOpeningRectangularChecks.layout ctx world work view.prepared origin
  have size : height (SingleOpeningAvailability.tag view.context work) = logSize ctx.parameters.code :=
    (SingleOpeningAvailability.tag_height view.context ctx world work view.prepared).trans dims.2.2
  have workRoot := (NativeGoldPcsOpeningChecks.prepared_parameters ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed
    ctx.opening ctx.fieldFuel world work view.prepared).2.2
  let moved : Fin (2^height (SingleOpeningAvailability.tag view.context work)) → Row :=
    fun position => payload (Fin.cast (by rw [size]) position)
  have raw : ∀ position, NativeGoldRawAvailability.frozenRaw dummy height (SingleOpeningAvailability.tag view.context work)
      ⟨work.root,view.log⟩ position = moved position := by
    intro position
    have recovered := (payload_or_bad dummy world history truthful (SingleOpeningAvailability.tag view.context work)
      ⟨work.root,view.log⟩ (view.snapshots (SingleOpeningAvailability.tag view.context work).2) moved
      (workRoot.trans (root.trans (commitment_cast world size payload).symm)) (hashed_cast world history size payload hashed)
      position).resolve_right bad
    change (MerkleAvailability.payloadAt NativeGoldColumnAuthentication.encoding dummy view.log work.root
      (BinaryTree.SkeletonLeafIndex.perfectEquiv _ position)).getD NativeGoldRawAvailability.emptyRow = _
    rw [recovered]
    rfl
  have spec := NativeGoldBlockCode.build_spec origin.tables origin.request.message origin.request.block origin.request.blowup
    ctx.parameters.code origin.constructed
  have dimensions := NativeGoldBlockCodeMeaning.constructor_dimensions origin.tables origin.request.message origin.request.block
    origin.request.blowup ctx.parameters.code origin.constructed
  let : NeZero ctx.parameters.code.blockWidth.val := ⟨by rw [spec.blockEq]; exact spec.dimensions.2.1⟩
  let domain := NTTButterfly.domain (logSize ctx.parameters.code) (goldValue ctx.parameters.code.domainRoot) origin.primitive
  let word : Fin (2^logSize ctx.parameters.code) → SingleOpeningRectangularData.Row ctx →
      Fin ctx.parameters.code.blockWidth.val → Goldilocks :=
    fun position row => BlockEncoder.encode domain
      (RowLayout.padded (m := ctx.parameters.code.messageBlocks.val) (b := ctx.parameters.code.blockWidth.val)
        (fun index => table row.1 index row.2)) position
  have source : SingleOpeningRectangularChecks.source ctx world work view.prepared
      (SingleOpeningRectangularChecks.Frozen dummy view.context work view.log) = word := by
    funext symbol row component
    have inside : symbol.val < 2^height (SingleOpeningAvailability.tag view.context work) := by
      rw [size]
      exact symbol.isLt
    have position : (Fin.ofNat (2^height (SingleOpeningAvailability.tag view.context work)) symbol.val) = ⟨symbol.val,inside⟩ :=
      Fin.ext (Nat.mod_eq_of_lt inside)
    simp only [SingleOpeningRectangularChecks.source,SingleOpeningRectangularChecks.Frozen,
      NativeGoldRawAvailability.frozenValue,position,raw,SingleOpeningRectangularData.rowEquiv_val]
    exact encoded origin.primitive symbol row.1 row.2 component
  have enough : ctx.parameters.code.messageBlocks.val ≤ Fintype.card (Fin (2^logSize ctx.parameters.code)) := by
    simpa only [Fintype.card_fin] using Nat.le_of_lt dimensions.2.1
  have coded : CommonSource.RowsIn (BlockCode.code domain ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val) word :=
    fun row => BlockEncoder.encode_mem_code domain _
  have decoded := CommonSource.decode_eq_of_nearby
    (BlockCode.code domain ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val) decoder
    (by rw [BlockCode.minDist domain _ _ dimensions.1,Fintype.card_fin]; exact margin) word word coded (by simp)
  have extracted : view.table decoder = table := by
    unfold SingleOpeningRectangularAcceptance.View.table
    rw [source]
    change RectangularMatrixResponse.extractTable domain origin.capacity
      (CommonSource.decode (BlockCode.code domain ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val) decoder word) = table
    rw [decoded]
    exact RectangularMatrixResponse.extractTable_encoded domain enough origin.capacity table
  refine ⟨(SingleOpeningExtractedTableMeaning.prepared_dimensions ctx world work view.prepared).2,?_⟩
  unfold NativeGoldSingleSourceMeaning.View.cube NativeGoldSingleSourceMeaning.View.tableCube
  rw [extracted]
  exact halves_reindex n _ _

/-- The calibrated decoder radius is below half the distance of the key code. -/
theorem radius_margin (bundle : ClassicalGoldRoleBundle.Bundle) :
    2*radius < 2^logSize (ClassicalGoldRoleBundle.parameters bundle .finalCoefficients).code-
      (ClassicalGoldRoleBundle.parameters bundle .finalCoefficients).code.messageBlocks.val+1 := by
  have compatible := ConstructedGoldPbsOpeningWork.target_matches bundle
  have valid := (NativeBrakedownCalibration.radius_valid .goldilocks
    (ConstructedGoldArithmeticCalibration.role .finalCoefficients)).2
  have height : logSize (ClassicalGoldRoleBundle.parameters bundle .finalCoefficients).code = _ := compatible.height
  have message : (ClassicalGoldRoleBundle.parameters bundle .finalCoefficients).code.messageBlocks.val = _ := compatible.message
  rw [height,message]
  unfold PCSParameters.distance at valid
  change 2*NativeBrakedownCalibration.radius .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients) < _
  omega

/-- Under the honest switching-key commitment, every decoded key source of an
accepted standard-entry run is the transform of the reference key row, or the
history is root-family `Bad`. -/
theorem keyRows_committed {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (factors : Factors dummy (original ctx) world prior reached history) (psi : Goldilocks)
    (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13)
    (committed : switchingCommitted (ClassicalGoldRoleBundle.parameters ctx.bundle .finalCoefficients) psi world history
      (publicFields ctx) key) :
    (∀ level half, keyRows factors level half = BlindRotationNTT.transform 10 psi (key.switching level half)) ∨
      NativeRootFamilyLifetime.Bad dummy history := by
  by_cases bad : NativeRootFamilyLifetime.Bad dummy history
  · exact Or.inr bad
  left
  intro level half
  have digits := standard_digits ctx memory world prior reached work progress computed
  let factor := factors ⟨2*level.val+1,by have := level.isLt; omega⟩
  obtain ⟨opened,found,source⟩ := key_source (original ctx) memory world prior reached work progress computed level.val
    (by rw [digits]; exact level.isLt) factor
  obtain ⟨root,listed,table,payload,reading,encoded,same,hashed⟩ := committed level
  have equal : opened = root := Option.some.inj (found.symm.trans listed)
  have opens : factor.receipt.call.source.root = commitment world payload := by
    rw [source]
    exact equal.trans same
  obtain ⟨length,decoded⟩ := (table_committed dummy _ world factor.receipt.work history _ factor.view truthful
    (ClassicalGoldRoleBundle.parameters ctx.bundle .finalCoefficients) factor.parameters radius (radius_margin ctx.bundle)
    table payload encoded opens hashed (2^10)).resolve_right bad
  have value : keyRows factors level = halves (2^10) (NativeGoldSingleSourceMeaning.View.cube factor.view radius) := rfl
  rw [value,decoded,reading length]

/-- `WrongKeyRows` against an honestly committed key is the hash event of the history. -/
theorem wrongKeyRows_bad {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (factors : Factors dummy (original ctx) world prior reached history) (psi : Goldilocks)
    (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13)
    (committed : switchingCommitted (ClassicalGoldRoleBundle.parameters ctx.bundle .finalCoefficients) psi world history
      (publicFields ctx) key)
    (wrong : WrongKeyRows psi key.switching factors) : NativeRootFamilyLifetime.Bad dummy history := by
  rcases keyRows_committed dummy ctx memory world history truthful prior reached work progress computed factors psi key committed with
    rows | bad
  · obtain ⟨level,half,different⟩ := wrong
    exact (different (rows level half)).elim
  · exact bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsKeyBinding
