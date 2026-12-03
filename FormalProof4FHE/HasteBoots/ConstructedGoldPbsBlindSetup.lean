module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSplit
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsKeyBinding
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupExists
@[expose] public section

/-! Honest-setup hypothesis for the sixteen bootstrapping-key roots of the
calibrated native Goldilocks PBS verifier, and binding of a committed root to
its candidate table.

New hypothesis (not part of any earlier theorem): `blindCommitted`, root
number `slot half level` of the bootstrapping key is the honest commitment, in
this world and observed in this history, of a block-encoded table whose
packed reading (`ConstructedGoldPbsBlindSplit.poly`) on each of the 728 active
rounds is the transform of the reference key row. Padding rounds are
unconstrained.

Claimed: for a rectangular view of an accepted single opening of an honestly
committed root, the decoded table is the committed table or the history is
root-family `Bad` (`view_table`); hence the candidate table of the view's
source key reads as the committed table (`candidate_committed`); the
calibrated main-source radius is below half the code distance
(`radius_margin`); and `blindCommitted` is satisfiable for the main-source
parameters of every bundle, every `psi`, world and reference key, by sixteen
roots and one truthful history (`blindCommitted_exists`).

Not claimed: that an accepted run has such a view (see
`ConstructedGoldPbsBlindKeyBinding`); that the history is produced by a setup
program; any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSetup
open ConstructedGoldPbsBlindSplit (poly slot radius)
open ConstructedGoldPbsSetup (Encodes commitment Hashed payload_or_bad observations observations_hashed hashed_mono)
open ConstructedGoldPbsKeyBinding (commitment_cast hashed_cast)
open ConstructedGoldPbsSetupExists (encodes_exists grid flat_grid)
open ConstructedGoldPbsIncrementSplit (flat)
open NativeGoldRelationCandidates (reading natural_reindex)
open NativeGoldKeySwitchProductCandidates (natural)
open NativeGoldNttLinkEvents (block)
open ClassicalGoldRoleBundle (Bundle parameters roleIndex entry entry_good)
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeMerkleShapeFamily (height)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored logSize)
open NativeLookupRequestWire (Row)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Poly Cipher)
open BlindRotationNTT (transform)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- `root` is the honest commitment, in `world` and observed in `history`, of
a table whose packed reading on the active rounds is the transform of `rows`. -/
def BlindCommitment (parameters : Parameters Stored) (psi : Goldilocks) (world : World) (history : List Observation)
    (rows : Fin 728 → Cipher goldilocksModulus (2^10)) (root : Digest) : Prop :=
  ∃ (table : Fin (2^parameters.leftVariables.val) → Fin parameters.code.messageLength.val → Fin parameters.width.val → Goldilocks)
    (payload : Fin (2^logSize parameters.code) → Row),
    (∀ (round : Fin 728) (target : Bool),
      poly (reading parameters table 4) round.val target = transform 10 psi (rows round target)) ∧
    Encodes parameters table payload ∧ root = commitment world payload ∧ Hashed world history payload

/-- Root number `slot half level` of `roots` is the honest commitment of the
transformed reference bootstrapping-key rows of that half and level. -/
def blindCommitted (parameters : Parameters Stored) (psi : Goldilocks) (world : World) (history : List Observation)
    (roots : List Digest) (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13) : Prop :=
  ∀ (half : Bool) (level : Fin 8), ∃ root, roots[slot half level]? = some root ∧
    BlindCommitment parameters psi world history (fun round => key.blind round half level) root

theorem blindCommitment_mono (parameters : Parameters Stored) (psi : Goldilocks) (world : World) (history later : List Observation)
    (included : history ⊆ later) (rows : Fin 728 → Cipher goldilocksModulus (2^10)) (root : Digest)
    (committed : BlindCommitment parameters psi world history rows root) :
    BlindCommitment parameters psi world later rows root := by
  obtain ⟨table,payload,reads,encoded,same,hashed⟩ := committed
  exact ⟨table,payload,reads,encoded,same,hashed_mono world history later included payload hashed⟩

/-- The table decoded from the source frozen under an honestly committed
root is the committed table, or the history is `Bad`. The argument is that of
`ConstructedGoldPbsKeyBinding.table_committed`, stated for the whole table. -/
theorem view_table (dummy : Digest) (ctx : Context) (world : World) (work : Prepared) (history : List Observation)
    (origin : CacheBackedSingleOpening.Origin ctx)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (truthful : ObservationReplay.Agrees world history)
    (decoder : ℕ) (margin : 2*decoder < 2^logSize ctx.parameters.code-ctx.parameters.code.messageBlocks.val+1)
    (table : Fin (2^ctx.parameters.leftVariables.val) → Fin ctx.parameters.code.messageLength.val →
      Fin ctx.parameters.width.val → Goldilocks)
    (payload : Fin (2^logSize ctx.parameters.code) → Row) (encoded : Encodes ctx.parameters table payload)
    (root : ctx.root = commitment world payload) (hashed : Hashed world history payload) :
    view.table decoder = table ∨ NativeRootFamilyLifetime.Bad dummy history := by
  classical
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
  unfold SingleOpeningRectangularAcceptance.View.table
  rw [source]
  change RectangularMatrixResponse.extractTable domain origin.capacity
    (CommonSource.decode (BlockCode.code domain ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val) decoder word) = table
  rw [decoded]
  exact RectangularMatrixResponse.extractTable_encoded domain enough origin.capacity table

/-- The common decoder at the key and log of a view of an honestly committed
root reads as the committed table, or the history is `Bad`. -/
theorem reading_committed (dummy : Digest) (ctx : Context) (world : World) (work : Prepared) (history : List Observation)
    (origin : CacheBackedSingleOpening.Origin ctx)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (truthful : ObservationReplay.Agrees world history) (source : Parameters Stored) (same : ctx.parameters = source)
    (primitive : GoldCommonSourceTable.Primitive source) (capacity : GoldCommonSourceTable.Capacity source)
    (decoder : ℕ) (margin : 2*decoder < 2^logSize source.code-source.code.messageBlocks.val+1)
    (table : Fin (2^source.leftVariables.val) → Fin source.code.messageLength.val → Fin source.width.val → Goldilocks)
    (payload : Fin (2^logSize source.code) → Row) (encoded : Encodes source table payload)
    (root : ctx.root = commitment world payload) (hashed : Hashed world history payload) (width : ℕ) :
    reading source (GoldCommonSourceTable.rectangular source primitive capacity dummy view.context ctx.root view.log decoder) width =
      reading source table width ∨ NativeRootFamilyLifetime.Bad dummy history := by
  subst same
  rcases view_table dummy ctx world work history origin view truthful decoder margin table payload encoded root hashed with
    extracted | bad
  · left
    rw [← NativeGoldSingleSelectedTable.view_table view decoder,extracted]
  · exact Or.inr bad

/-- The candidate table of the source key of a view of an honestly committed
main-source root reads as the committed table, or the history is `Bad`. -/
theorem candidate_committed (bundle : Bundle) (dummy : Digest) (ctx : Context) (world : World) (work : Prepared)
    (history : List Observation) (origin : CacheBackedSingleOpening.Origin ctx)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (truthful : ObservationReplay.Agrees world history) (same : ctx.parameters = parameters bundle .coefficients)
    (margin : 2*radius < 2^logSize (parameters bundle .coefficients).code-(parameters bundle .coefficients).code.messageBlocks.val+1)
    (table : Fin (2^(parameters bundle .coefficients).leftVariables.val) → Fin (parameters bundle .coefficients).code.messageLength.val →
      Fin (parameters bundle .coefficients).width.val → Goldilocks)
    (payload : Fin (2^logSize (parameters bundle .coefficients).code) → Row)
    (encoded : Encodes (parameters bundle .coefficients) table payload)
    (root : ctx.root = commitment world payload) (hashed : Hashed world history payload) (width : ℕ) :
    ConstructedGoldPbsBlindSplit.table bundle dummy history (view.context,ctx.root) width =
      reading (parameters bundle .coefficients) table width ∨ NativeRootFamilyLifetime.Bad dummy history := by
  unfold ConstructedGoldPbsBlindSplit.table
  dsimp only
  rw [NativeGoldSingleSourceMeaning.View.selected_log view]
  exact reading_committed dummy ctx world work history origin view truthful _ same _ _ radius margin table payload encoded root hashed width

/-- The calibrated decoder radius is below half the distance of the main-source code. -/
theorem radius_margin (bundle : Bundle) :
    2*radius < 2^logSize (parameters bundle .coefficients).code-(parameters bundle .coefficients).code.messageBlocks.val+1 := by
  have compatible := (ClassicalGoldRoleBundle.target bundle (roleIndex .coefficients)).compatible
  have valid := (NativeBrakedownCalibration.radius_valid .goldilocks
    (ConstructedGoldArithmeticCalibration.role .coefficients)).2
  have height : logSize (parameters bundle .coefficients).code = NativeBrakedownCalibration.height .goldilocks
      (ConstructedGoldArithmeticCalibration.role .coefficients) := compatible.height
  have message : (parameters bundle .coefficients).code.messageBlocks.val = NativeBrakedownCalibration.message .goldilocks
      (ConstructedGoldArithmeticCalibration.role .coefficients) := compatible.message
  rw [height,message]
  unfold PCSParameters.distance at valid
  change 2*NativeBrakedownCalibration.radius .goldilocks (ConstructedGoldArithmeticCalibration.role .coefficients) < _
  omega

/-- The natural reading of the cube source of `grid` at a cell and lane inside the layout. -/
theorem natural_grid (source : Parameters Stored) (back : ℕ) (length : source.code.messageLength.val = 2^back)
    (values : ℕ → Goldilocks) (width position : ℕ) (lane : Fin width)
    (cell : position < 2^(source.leftVariables.val+back)) (inside : lane.val < source.width.val) :
    natural (QueryRectangularNativeMeaning.source source back length (grid source values)) width position lane =
      values (position*source.width.val+lane.val) := by
  have positive : 0 < source.width.val := Nat.zero_lt_of_lt inside
  have bound : position*source.width.val+lane.val < 2^(source.leftVariables.val+back)*source.width.val := by
    have step := Nat.mul_le_mul_right source.width.val (Nat.succ_le_of_lt cell)
    rw [Nat.succ_mul] at step
    omega
  have quotient : (position*source.width.val+lane.val)/source.width.val = position := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt inside,Nat.zero_add]
  have remainder : (position*source.width.val+lane.val)%source.width.val = lane.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt inside]
  rw [← flat_grid source back length values _ bound]
  unfold natural flat
  rw [dite_eq_left ⟨cell,inside⟩,dite_eq_left bound]
  simp only [quotient,remainder]

/-- One column of the main-source parameter object fits a native vector. -/
theorem column_fits (bundle : Bundle) :
    2^(parameters bundle .coefficients).leftVariables.val*(parameters bundle .coefficients).width.val*
      (parameters bundle .coefficients).code.blockWidth.val < 2^64 := by
  obtain ⟨result,_,encoded⟩ := NativeGoldParameterInitialization.finish_origin _ _ _
    (entry_good bundle (roleIndex .coefficients)).2
  have spec := NativeGoldEncodedParameters.build_spec _ _ _ encoded
  obtain ⟨_,_,_,blocks,_⟩ := of_decide_eq_true spec.shape
  obtain ⟨_,_,_,total,_⟩ := spec.fits
  change 2^(parameters bundle .coefficients).leftVariables.val*(parameters bundle .coefficients).width.val*
    (parameters bundle .coefficients).code.blocks.val*(parameters bundle .coefficients).code.blockWidth.val < 2^64 at total
  change (parameters bundle .coefficients).code.blocks.val ≠ 0 at blocks
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) total
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero blocks)

/-- The row length of the main-source parameter object is the native split. -/
theorem message_length (bundle : Bundle) :
    (parameters bundle .coefficients).code.messageLength.val =
      2^((parameters bundle .coefficients).numVariables.val-(parameters bundle .coefficients).leftVariables.val) := by
  obtain ⟨result,_,encoded⟩ := NativeGoldParameterInitialization.finish_origin _ _ _
    (entry_good bundle (roleIndex .coefficients)).2
  exact (of_decide_eq_true (NativeGoldEncodedParameters.build_spec _ _ _ encoded).shape).1

/-- The main-source layout: 19 variables in `2^19` cells of width 4. -/
theorem layout (bundle : Bundle) :
    (parameters bundle .coefficients).leftVariables.val+
      ((parameters bundle .coefficients).numVariables.val-(parameters bundle .coefficients).leftVariables.val) = 19 ∧
      (parameters bundle .coefficients).width.val = 4 := by
  obtain ⟨arity,width,left,_⟩ := ClassicalGoldRoleBundle.stage_geometry bundle .coefficients
  rw [arity,width,left]
  decide +kernel

/-- The packed scalar sequence of 728 pairs of polynomial rows: scalar
`index + 1024*(round + 1024*half)`; zero on padding rounds. -/
def line (rows : Fin 728 → Cipher goldilocksModulus (2^10)) (position : ℕ) : Goldilocks :=
  if active : position/2^10%2^10 < 728 then
    rows ⟨position/2^10%2^10,active⟩ (decide (position/2^10/2^10 = 1)) ⟨position%2^10,Nat.mod_lt _ (by decide)⟩
  else 0

/-- The reading of `grid` at the cell and lane of a scalar inside the layout. -/
theorem reading_grid (bundle : Bundle) (values : ℕ → Goldilocks) (scalar : ℕ) (inside : scalar < 2^21) (lane : scalar%4 < 4) :
    reading (parameters bundle .coefficients) (grid (parameters bundle .coefficients) values) 4 (scalar/4) ⟨scalar%4,lane⟩ =
      values scalar := by
  obtain ⟨cells,width⟩ := layout bundle
  have cell : scalar/4 < 2^((parameters bundle .coefficients).leftVariables.val+
      ((parameters bundle .coefficients).numVariables.val-(parameters bundle .coefficients).leftVariables.val)) := by
    rw [cells]
    omega
  unfold reading
  rw [dite_eq_left (message_length bundle),
    natural_grid _ _ (message_length bundle) values 4 (scalar/4) ⟨scalar%4,lane⟩ cell (by rw [width]; exact lane),width,
    Nat.div_add_mod']

/-- The packed reading of `grid` of `line` on an active round is the given row. -/
theorem poly_grid (bundle : Bundle) (rows : Fin 728 → Cipher goldilocksModulus (2^10)) (round : Fin 728) (target : Bool) :
    poly (reading (parameters bundle .coefficients) (grid (parameters bundle .coefficients) (line rows)) 4) round.val target =
      rows round target := by
  funext index
  have small := index.isLt
  have active := round.isLt
  have inside : (round.val+2^10*(if target then 1 else 0 : ℕ))*2^10+index.val < 2^21 := by
    cases target <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega
  have row : ((round.val+2^10*(if target then 1 else 0 : ℕ))*2^10+index.val)/2^10%2^10 = round.val := by
    cases target <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega
  have bit : decide (((round.val+2^10*(if target then 1 else 0 : ℕ))*2^10+index.val)/2^10/2^10 = 1) = target := by
    cases target <;> simp only [↓reduceIte,Bool.false_eq_true,decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have inner : ((round.val+2^10*(if target then 1 else 0 : ℕ))*2^10+index.val)%2^10 = index.val := by
    cases target <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega
  unfold poly block
  rw [dite_eq_left (by decide : 0 < 4),reading_grid bundle (line rows) _ inside]
  unfold line
  rw [dite_eq_left (by rw [row]; exact active)]
  simp only [row,bit,inner,Fin.eta]

/-- Honest bootstrapping-key commitments exist for the main-source parameters. -/
theorem blindCommitment_exists (bundle : Bundle) (psi : Goldilocks) (world : World)
    (rows : Fin 728 → Cipher goldilocksModulus (2^10)) :
    ∃ (root : Digest) (history : List Observation), ObservationReplay.Agrees world history ∧
      BlindCommitment (parameters bundle .coefficients) psi world history rows root := by
  let values := line (fun round target => transform 10 psi (rows round target))
  obtain ⟨payload,encoded⟩ := encodes_exists (parameters bundle .coefficients) (column_fits bundle)
    (grid (parameters bundle .coefficients) values)
  have hashed := observations_hashed world payload
  exact ⟨commitment world payload,observations world payload,hashed.2,
    grid (parameters bundle .coefficients) values,payload,fun round target => poly_grid bundle _ round target,encoded,rfl,hashed.1⟩

/-- `blindCommitted` is satisfiable: for every reference key there are
sixteen roots and one truthful history. -/
theorem blindCommitted_exists (bundle : Bundle) (psi : Goldilocks) (world : World)
    (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13) :
    ∃ (roots : List Digest) (history : List Observation), roots.length = 16 ∧ ObservationReplay.Agrees world history ∧
      blindCommitted (parameters bundle .coefficients) psi world history roots key := by
  choose root history truthful committed using fun index : Fin 16 =>
    blindCommitment_exists bundle psi world (fun round => key.blind round (decide (8 ≤ index.val)) ⟨index.val%8,Nat.mod_lt _ (by decide)⟩)
  refine ⟨List.ofFn root,(List.finRange 16).flatMap history,List.length_ofFn,?_,?_⟩
  · intro entry member
    obtain ⟨index,_,inside⟩ := List.mem_flatMap.mp member
    exact truthful index entry inside
  · intro half level
    have bound : slot half level < 16 := by
      have := level.isLt
      unfold slot
      cases half <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega
    have side : decide (8 ≤ slot half level) = half := by
      have := level.isLt
      unfold slot
      cases half <;> simp only [↓reduceIte,Bool.false_eq_true,decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
    have digit : (⟨slot half level%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = level := by
      apply Fin.ext
      have := level.isLt
      unfold slot
      cases half <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega
    refine ⟨root ⟨slot half level,bound⟩,?_,blindCommitment_mono _ psi world (history ⟨slot half level,bound⟩) _ ?_ _ _ ?_⟩
    · simp only [List.getElem?_ofFn,bound,↓reduceDIte]
    · exact fun entry inside => List.mem_flatMap.mpr ⟨⟨slot half level,bound⟩,List.mem_finRange _,inside⟩
    · have chosen := committed ⟨slot half level,bound⟩
      simp only [side,digit] at chosen
      exact chosen

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSetup
