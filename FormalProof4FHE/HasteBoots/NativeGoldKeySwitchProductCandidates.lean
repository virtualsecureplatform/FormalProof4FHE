module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationRecovery
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
@[expose] public section

/-! Deterministic helpers for candidate factor tables of the key-product
relation.

Claimed: a cube/lane table read at natural cell positions folds to its
ordered query fold (`natural_fold`); the compiled product expression on
arbitrary field values is the digit/key sum minus the last factor
(`expression_values`); every receipt of an accepted relation opens the source
and received value of its own slot at the common ZeroCheck query
(`receipt_call`).

Not claimed: any probability bound or any statement about the tables. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductCandidates
open NativeGoldKeySwitchProductFrames (factorValue expression_product)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- A cube/lane table read at a natural cell position and a lane of a
possibly different nominal width; zero outside. -/
def natural {n w : ℕ} (table : MatrixFold.Cube n → Fin w → Goldilocks) (width : ℕ) (position : ℕ) (lane : Fin width) : Goldilocks :=
  if inside : position < 2^n ∧ lane.val < w then table ((FlatMatrixFold.index n).symm ⟨position,inside.1⟩) ⟨lane.val,inside.2⟩ else 0

theorem natural_extend {n w : ℕ} (table : MatrixFold.Cube n → Fin w → Goldilocks) :
    natural table w = NativeGoldTailSource.extend w n table := by
  funext position lane
  unfold natural NativeGoldTailSource.extend
  by_cases bound : position < 2^n
  · rw [dite_eq_left ⟨bound,lane.isLt⟩,dite_eq_left bound]
  · rw [dite_eq_right (fun both => bound both.1),dite_eq_right bound]
    rfl

/-- The natural reading folds to the ordered query fold of the table. -/
theorem natural_fold {w width : ℕ} (same : w = width) (models pairs : List Pair) (equal : models = pairs)
    (table : MatrixFold.Cube models.length → Fin w → Goldilocks) :
    List.ofFn (NativeGoldTailSource.fold width pairs (natural table width) 0) =
      List.ofFn ((NativeGoldPackedFoldQuery.query w models).fold table) := by
  subst same
  subst equal
  rw [natural_extend,NativeGoldTailSource.query_extend]

/-- Factor value at a natural slot; zero outside. -/
def get {count : ℕ} (values : Fin count → Goldilocks) (slot : ℕ) : Goldilocks :=
  if inside : slot < count then values ⟨slot,inside⟩ else 0

/-- A word representing a field value. -/
def word (value : Goldilocks) : GoldWord :=
  ⟨value.val,lt_trans (ZMod.val_lt value) (by decide +kernel : goldilocksModulus < 2^64)⟩

theorem gold_word (value : Goldilocks) : goldValue (word value) = value := by
  change ((value.val : ℕ) : Goldilocks) = value
  exact ZMod.natCast_zmod_val value

/-- Constant rows carrying given field values in every lane. -/
def rows (shape : NativeGoldPackedShape.Shape) (values : Fin shape.numFactors.val → Goldilocks) : List NativeLookupRequestWire.Row :=
  List.ofFn (fun factor : Fin shape.numFactors.val =>
    (⟨List.replicate shape.width.val (word (values factor)),by rw [List.length_replicate]; exact shape.width.isLt⟩ :
      NativeLookupRequestWire.Row))

/-- The compiled key-product expression on arbitrary field values. -/
theorem expression_values (input : NativeGoldKeySwitchWire.Input) (digits : NativeUsizeMessage.Usize)
    (shape : NativeGoldPackedShape.Shape) (computed : NativeGoldKeySwitchWire.productShape input digits = some shape)
    (admitted : NativeGoldPackedShape.Admitted shape) (values : Fin shape.numFactors.val → Goldilocks) (lane : Fin shape.width.val) :
    PackedSumcheckRound.expression (arity shape) (coefficient shape) (factorIndex shape admitted) values =
      ((List.range digits.val).map (fun index => get values (2*index) * get values (2*index+1))).sum - get values (2*digits.val) := by
  have count : (rows shape values).length = shape.numFactors.val := List.length_ofFn
  have widths : ∀ row ∈ rows shape values, row.val.length = shape.width.val := by
    intro row member
    obtain ⟨factor,rfl⟩ := List.mem_ofFn.mp member
    exact List.length_replicate
  have same : NativeGoldPackedExpressionMeaning.expression shape admitted (rows shape values) count widths lane =
      PackedSumcheckRound.expression (arity shape) (coefficient shape) (factorIndex shape admitted) values := by
    unfold NativeGoldPackedExpressionMeaning.expression
    congr 1
    funext factor
    simp only [NativeGoldPackedExpressionMeaning.factorWord,rows,List.getElem_ofFn,List.getElem_replicate,gold_word]
  have value : ∀ slot, factorValue (rows shape values) slot lane.val = get values slot := by
    intro slot
    unfold factorValue get
    by_cases inside : slot < shape.numFactors.val
    · have bound : slot < (rows shape values).length := by rw [count]; exact inside
      rw [dite_eq_left inside,List.getElem?_eq_getElem bound,Option.bind_some]
      simp only [rows,List.getElem_ofFn,List.getElem?_replicate,ite_eq_left lane.isLt,Option.getD_some,gold_word]
    · have outside : (rows shape values)[slot]? = none := List.getElem?_eq_none (by rw [count]; omega)
      rw [dite_eq_right inside,outside]
      simp [goldValue]
  rw [← same,expression_product input digits shape computed _ admitted count widths lane]
  simp only [value]

/-- Every receipt of an accepted relation opens the source and the received
value of its own slot at the common ZeroCheck query. -/
theorem receipt_call {Memory : Type} (ctx : NativeGoldRelationVerification.Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (parent : NativeTranscript.Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldRelationVerification.program ctx choose memory) world).run.1 =
      .verification prepared machine claim query parent (.done progress))
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ progress.receipts) :
    ctx.sources.val[receipt.call.index]? = some receipt.call.source ∧
      ctx.proof.values.val[receipt.call.index]? = some receipt.call.value ∧ receipt.call.query = query := by
  have order := NativeGoldRelationAccepted.opening_order ctx choose memory world prepared machine claim query parent progress executed
  have listed : receipt.call ∈ progress.receipts.map NativeGoldRelationOpenings.Receipt.call := List.mem_map_of_mem member
  rw [order] at listed
  obtain ⟨entry,inside,same⟩ := List.mem_map.mp listed
  obtain ⟨item,index⟩ := entry
  have found : (NativeGoldRelationVerification.items ctx)[index]? = some item := List.mem_zipIdx_iff_getElem?.mp inside
  unfold NativeGoldRelationVerification.items at found
  have outer := List.getElem?_zip_eq_some.mp found
  have pair := List.getElem?_zip_eq_some.mp outer.1
  rw [← same]
  exact ⟨pair.1,pair.2,rfl⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductCandidates
