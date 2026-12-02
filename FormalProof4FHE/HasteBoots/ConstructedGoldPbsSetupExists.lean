module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetup
@[expose] public section

/-! Satisfiability of the honest-setup hypothesis of
`ConstructedGoldPbsSetup` for the role-two parameter object of every
construction bundle.

Claimed: every table has a column payload with `Encodes`, when the column
length `2^left*width*blockWidth` is below `2^64` (`encodes_exists`); the flat
reading of the table `grid` is any prescribed scalar sequence (`flat_grid`);
for the role-two parameters of every bundle, every `psi`, world and pair of
key rows there are a root and a truthful history with `KeyCommitment`
(`keyCommitment_exists`), where the reading condition of `KeyCommitment` is
proved for the actual flat layout of `2*1024` cells, and its length premise
holds (`message_length`); for
every reference key there are thirteen roots and one truthful history with
`switchingCommitted`, hence `SetupDecoding`, for all public fields carrying
these roots (`switchingCommitted_exists`, `setupDecoding_exists`).

Not claimed: that the history is produced by a setup program or is a machine
history; that an accepted verifier run exists for these roots; any statement
about the bootstrapping-key roots, `switchingContext` or the verifier
identifier; canonicity of the payload words beyond their field values. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupExists
open ConstructedGoldPbsSetup (Encodes KeyCommitment switchingCommitted SetupDecoding commitment observations
  observations_hashed keyCommitment_mono)
open ConstructedGoldPbsExperiment (Public Reference claimedInput)
open ConstructedGoldPbsIncrementSplit (flat halves)
open NativeGoldKeySwitchMeaning (address address_bound)
open ClassicalGoldRoleBundle (Bundle parameters roleIndex entry entry_good)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored logSize)
open NativeLookupRequestWire (Row)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Cipher)
open NativeRootMessage (Digest)
open NativePrefixCodec (Vector)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
noncomputable section

/-- The canonical word of a field value. -/
def word (value : Goldilocks) : GoldWord :=
  ⟨value.val,(ZMod.val_lt value).trans (by decide)⟩

theorem word_value (value : Goldilocks) : goldValue (word value) = value :=
  ZMod.natCast_zmod_val value

/-- Every table has a column payload with the encoded field values, when one
column fits a native vector. -/
theorem encodes_exists (parameters : Parameters Stored)
    (fits : 2^parameters.leftVariables.val*parameters.width.val*parameters.code.blockWidth.val < 2^64)
    (table : Fin (2^parameters.leftVariables.val) → Fin parameters.code.messageLength.val → Fin parameters.width.val → Goldilocks) :
    ∃ payload : Fin (2^logSize parameters.code) → Row, Encodes parameters table payload := by
  classical
  let cell : Fin (2^logSize parameters.code) → ℕ → ℕ → ℕ → Goldilocks := fun position left lane component =>
    if primitive : IsPrimitiveRoot (goldValue parameters.code.domainRoot) (2^(logSize parameters.code+1)) then
      if leftBound : left < 2^parameters.leftVariables.val then
        if laneBound : lane < parameters.width.val then
          if componentBound : component < parameters.code.blockWidth.val then
            BlockEncoder.encode (NTTButterfly.domain (logSize parameters.code) (goldValue parameters.code.domainRoot) primitive)
              (RowLayout.padded (m := parameters.code.messageBlocks.val) (b := parameters.code.blockWidth.val)
                (fun index => table ⟨left,leftBound⟩ index ⟨lane,laneBound⟩)) position ⟨component,componentBound⟩
          else 0
        else 0
      else 0
    else 0
  refine ⟨fun position => ⟨List.ofFn (fun index : Fin (2^parameters.leftVariables.val*parameters.width.val*parameters.code.blockWidth.val) =>
    word (cell position (index.val/parameters.code.blockWidth.val/parameters.width.val)
      (index.val/parameters.code.blockWidth.val%parameters.width.val) (index.val%parameters.code.blockWidth.val))),
    by rw [List.length_ofFn]; exact fits⟩,?_⟩
  intro primitive position left lane component
  have rowBound : left.val*parameters.width.val+lane.val+1 ≤ 2^parameters.leftVariables.val*parameters.width.val := by
    have step := Nat.mul_le_mul_right parameters.width.val (Nat.succ_le_of_lt left.isLt)
    rw [Nat.succ_mul] at step
    have := lane.isLt
    omega
  have inside : (left.val*parameters.width.val+lane.val)*parameters.code.blockWidth.val+component.val <
      2^parameters.leftVariables.val*parameters.width.val*parameters.code.blockWidth.val := by
    have step := Nat.mul_le_mul_right parameters.code.blockWidth.val rowBound
    rw [Nat.add_mul,Nat.one_mul] at step
    have := component.isLt
    omega
  have blockPositive : 0 < parameters.code.blockWidth.val := Nat.zero_lt_of_lt component.isLt
  have widthPositive : 0 < parameters.width.val := Nat.zero_lt_of_lt lane.isLt
  have row : ((left.val*parameters.width.val+lane.val)*parameters.code.blockWidth.val+component.val)/parameters.code.blockWidth.val =
      left.val*parameters.width.val+lane.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ blockPositive,Nat.div_eq_of_lt component.isLt,Nat.zero_add]
  have inner : ((left.val*parameters.width.val+lane.val)*parameters.code.blockWidth.val+component.val)%parameters.code.blockWidth.val =
      component.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt component.isLt]
  have outer : (left.val*parameters.width.val+lane.val)/parameters.width.val = left.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ widthPositive,Nat.div_eq_of_lt lane.isLt,Nat.zero_add]
  have middle : (left.val*parameters.width.val+lane.val)%parameters.width.val = lane.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lane.isLt]
  simp only [NativeGoldColumnChecks.view,List.getElem?_ofFn,inside,↓reduceDIte,Option.getD_some,word_value,row,inner,outer,middle]
  simp only [cell,primitive,left.isLt,lane.isLt,component.isLt,↓reduceDIte,Fin.eta]

/-- The table whose flat scalar/lane reading is `values`. -/
def grid (parameters : Parameters Stored) (values : ℕ → Goldilocks) :
    Fin (2^parameters.leftVariables.val) → Fin parameters.code.messageLength.val → Fin parameters.width.val → Goldilocks :=
  fun left index lane => values ((left.val+2^parameters.leftVariables.val*index.val)*parameters.width.val+lane.val)

/-- The flat reading of the cube source of `grid` is the prescribed sequence. -/
theorem flat_grid (parameters : Parameters Stored) (back : ℕ) (length : parameters.code.messageLength.val = 2^back)
    (values : ℕ → Goldilocks) (position : ℕ)
    (inside : position < 2^(parameters.leftVariables.val+back)*parameters.width.val) :
    flat (QueryRectangularNativeMeaning.source parameters back length (grid parameters values)) position = values position := by
  have cellBound : position/parameters.width.val < 2^(parameters.leftVariables.val+back) :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  have bound : position/parameters.width.val/2^parameters.leftVariables.val < 2^back :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact cellBound)
  simp only [flat,inside,↓reduceDIte,QueryRectangularNativeMeaning.source,SubclaimSourceLayout.source,Equiv.apply_symm_apply,
    SubclaimSourceLayout.lookup,bound,grid,Fin.val_cast]
  rw [Nat.mod_add_div,Nat.div_add_mod']

/-- The scalar sequence of two polynomial rows in the mask/body layout. -/
def line (n : ℕ) (rows : Cipher goldilocksModulus n) (position : ℕ) : Goldilocks :=
  if low : position < n then rows false ⟨position,low⟩
  else if high : position-n < n then rows true ⟨position-n,high⟩ else 0

theorem line_address (n : ℕ) (rows : Cipher goldilocksModulus n) (half : Bool) (index : Fin n) :
    line n rows (address n half index) = rows half index := by
  cases half
  · simp only [line,address,Bool.false_eq_true,↓reduceIte,Nat.zero_add,index.isLt,↓reduceDIte,Fin.eta]
  · simp only [line,address,↓reduceIte,Nat.not_lt.mpr (Nat.le_add_right n index.val),↓reduceDIte,Nat.add_sub_cancel_left,
      index.isLt,Fin.eta]

/-- One column of the role-two parameter object fits a native vector. -/
theorem column_fits (bundle : Bundle) :
    2^(parameters bundle .finalCoefficients).leftVariables.val*(parameters bundle .finalCoefficients).width.val*
      (parameters bundle .finalCoefficients).code.blockWidth.val < 2^64 := by
  obtain ⟨result,_,encoded⟩ := NativeGoldParameterInitialization.finish_origin _ _ _
    (entry_good bundle (roleIndex .finalCoefficients)).2
  have spec := NativeGoldEncodedParameters.build_spec _ _ _ encoded
  obtain ⟨_,_,_,blocks,_⟩ := of_decide_eq_true spec.shape
  obtain ⟨_,_,_,total,_⟩ := spec.fits
  change 2^(parameters bundle .finalCoefficients).leftVariables.val*(parameters bundle .finalCoefficients).width.val*
    (parameters bundle .finalCoefficients).code.blocks.val*(parameters bundle .finalCoefficients).code.blockWidth.val < 2^64 at total
  change (parameters bundle .finalCoefficients).code.blocks.val ≠ 0 at blocks
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) total
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero blocks)

/-- The length premise of the reading condition of `KeyCommitment` holds for
the role-two parameter object. -/
theorem message_length (bundle : Bundle) :
    (parameters bundle .finalCoefficients).code.messageLength.val =
      2^((parameters bundle .finalCoefficients).numVariables.val-(parameters bundle .finalCoefficients).leftVariables.val) := by
  obtain ⟨result,_,encoded⟩ := NativeGoldParameterInitialization.finish_origin _ _ _
    (entry_good bundle (roleIndex .finalCoefficients)).2
  exact (of_decide_eq_true (NativeGoldEncodedParameters.build_spec _ _ _ encoded).shape).1

/-- The role-two flat layout has exactly `2*1024` cells. -/
theorem layout (bundle : Bundle) :
    2^((parameters bundle .finalCoefficients).leftVariables.val+
      ((parameters bundle .finalCoefficients).numVariables.val-(parameters bundle .finalCoefficients).leftVariables.val))*
        (parameters bundle .finalCoefficients).width.val = 2*2^10 := by
  obtain ⟨arity,width,left,_⟩ := ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients
  rw [arity,width,left]
  decide +kernel

/-- Honest key commitments exist: for the role-two parameters of every bundle
and every pair of key rows there are a root and a truthful history with
`KeyCommitment`. The table is `grid` of the transformed rows; its flat reading
is the transformed rows for the actual message length. -/
theorem keyCommitment_exists (bundle : Bundle) (psi : Goldilocks) (world : World) (rows : Cipher goldilocksModulus (2^10)) :
    ∃ (root : Digest) (history : List Observation), ObservationReplay.Agrees world history ∧
      KeyCommitment (parameters bundle .finalCoefficients) psi world history rows root := by
  let values := line (2^10) (fun half => BlindRotationNTT.transform 10 psi (rows half))
  obtain ⟨payload,encoded⟩ := encodes_exists (parameters bundle .finalCoefficients) (column_fits bundle)
    (grid (parameters bundle .finalCoefficients) values)
  have hashed := observations_hashed world payload
  refine ⟨commitment world payload,observations world payload,hashed.2,
    grid (parameters bundle .finalCoefficients) values,payload,?_,encoded,rfl,hashed.1⟩
  intro length
  funext half index
  change flat _ (address (2^10) half index) = _
  rw [flat_grid (parameters bundle .finalCoefficients) _ length values _
    (by rw [layout bundle]; exact address_bound (2^10) half index)]
  exact line_address (2^10) _ half index

/-- Honest switching-key commitments exist: thirteen roots and one truthful
history such that all public fields carrying these roots satisfy
`switchingCommitted` for the given reference key. -/
theorem switchingCommitted_exists (bundle : Bundle) (psi : Goldilocks) (world : World)
    (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13) :
    ∃ (roots : Vector Digest) (history : List Observation), roots.val.length = 13 ∧ ObservationReplay.Agrees world history ∧
      ∀ fields : Public, fields.switchingRoots = roots →
        switchingCommitted (parameters bundle .finalCoefficients) psi world history fields key := by
  choose root history truthful committed using fun level : Fin 13 =>
    keyCommitment_exists bundle psi world (key.switching level)
  refine ⟨⟨List.ofFn root,by rw [List.length_ofFn]; decide⟩,(List.finRange 13).flatMap history,List.length_ofFn,?_,?_⟩
  · intro entry member
    obtain ⟨level,_,inside⟩ := List.mem_flatMap.mp member
    exact truthful level entry inside
  · intro fields same level
    refine ⟨root level,?_,keyCommitment_mono _ psi world (history level) _ ?_ _ _ (committed level)⟩
    · rw [same]
      simp only [List.getElem?_ofFn,level.isLt,↓reduceDIte,Fin.eta]
    · exact fun entry inside => List.mem_flatMap.mpr ⟨level,List.mem_finRange level,inside⟩

/-- The honest-setup decoding is satisfiable: for every reference key there
are roots and a truthful history such that all public fields carrying these
roots decode to the reference with that key, the statement's inputs and the
field's stride. -/
theorem setupDecoding_exists (bundle : Bundle) (psi : Goldilocks) (world : World)
    (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13) :
    ∃ (roots : Vector Digest) (history : List Observation), roots.val.length = 13 ∧ ObservationReplay.Agrees world history ∧
      ∀ fields : Public, fields.switchingRoots = roots →
        SetupDecoding (parameters bundle .finalCoefficients) psi world history fields
          ⟨fields.lutStep.val,key,claimedInput fields.statement⟩ := by
  obtain ⟨roots,history,count,truthful,committed⟩ := switchingCommitted_exists bundle psi world key
  exact ⟨roots,history,count,truthful,fun fields same => ⟨rfl,rfl,committed fields same⟩⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupExists
