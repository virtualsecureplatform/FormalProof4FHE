module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery
public import FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt
public import FormalProof4FHE.HasteBoots.SingleOpeningExtractedTableMeaning
public import FormalProof4FHE.HasteBoots.QueryNativeInterpretationComplete
public import FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog
@[expose] public section

/-! The original raw single-PCS query folds the actual accepted rectangular
view's source. Query interpretation and physical dimensions come from its
prepared execution; raw claim words are projected only after their bytes are
fixed. These are deterministic analysis adapters, not source extraction for
application knowledge or an adaptive probability bound. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldPcsWire (Query)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem query_ext {F : Type} {width n : ℕ} (left right : PackedSumcheckSubclaim.Query F width n)
    (same : left.toList = right.toList) : left = right := by
  induction left with
  | nil => cases right; rfl
  | cons pair tail ih =>
      cases right with
      | cons other rest =>
          have head := List.cons.inj same
          cases head.1
          cases ih rest head.2
          rfl

theorem native_fold_source {n : ℕ} (parameters : Parameters Stored) (raw : Query) (back : ℕ)
    (length : raw.models.length = n) (dimensions : n = parameters.leftVariables.val+back)
    (messageLength : parameters.code.messageLength.val = 2^back)
    (query : ExtensionQuery.Broadcast Goldilocks parameters.width.val n)
    (read : NativeGoldCoefficientsQuery.interpret parameters.width.val n ⟨raw.models,none⟩ = some query)
    (table : Fin (2^parameters.leftVariables.val) → Fin parameters.code.messageLength.val → Fin parameters.width.val → Goldilocks) :
    (NativeGoldPackedFoldQuery.query parameters.width.val raw.models).fold
      (QueryReindex.source (length.trans dimensions) (QueryRectangularNativeMeaning.source parameters back messageLength table)) =
      matrixEvaluation (SingleOpeningFixedResponseData.left parameters raw) (SingleOpeningFixedResponseData.right parameters raw) table := by
  subst n
  have same : query.query = NativeGoldPackedFoldQuery.query parameters.width.val raw.models :=
    query_ext _ _ ((QueryRectangularNativeMeaning.interpreted_list _ _ _ _ read).trans
      (NativeGoldPackedFoldQuery.query_list _ _).symm)
  rw [←same]
  exact QueryRectangularNativeMeaning.fold_source_arity parameters raw back query read messageLength dimensions table

theorem fold_models (width : ℕ) (left right : List NativeGoldCoefficientsQuery.Pair) (same : left = right)
    (source : MatrixFold.Cube right.length → Fin width → Goldilocks) :
    (NativeGoldPackedFoldQuery.query width left).fold (QueryReindex.source (congrArg List.length same) source) =
      (NativeGoldPackedFoldQuery.query width right).fold source := by
  cases same
  rfl

theorem claim_width (ctx : Context) (world : World) (work : Prepared)
    (prepared : (run ctx.prefix world).run.1 = .prepared work) : ctx.claimed.val.length = ctx.parameters.width.val := by
  obtain ⟨sample,receipt⟩ := SingleOpeningSamplingReceipt.ofPreparation ctx world work prepared
  obtain ⟨receipt⟩ := receipt
  have checked := NativeGoldPcsBinding.bound_check NativeGoldBlockCode.description.row ctx.parameters ctx.transcript ctx.root ctx.query
    ctx.claimed world receipt.bound receipt.binding
  exact ((NativeGoldPcsBinding.check_iff _ _ _).mp checked).2.1
theorem claimed_words (ctx : Context) (world : World) (work : Prepared)
    (prepared : (run ctx.prefix world).run.1 = .prepared work) :
    List.ofFn (SingleOpeningRectangularData.claimed ctx) = ctx.claimed.val.map goldValue := by
  have size := claim_width ctx world work prepared
  apply List.ext_getElem (by simp only [List.length_ofFn,List.length_map,size])
  intro index inside other
  have bound : index < ctx.claimed.val.length := by
    rw [size]
    simpa only [List.length_ofFn] using inside
  simp only [List.getElem_ofFn,SingleOpeningRectangularData.claimed,List.getElem_map,List.getElem?_eq_getElem bound,Option.getD_some]

namespace View
variable {dummy : Digest} {ctx : Context} {world : World} {work : Prepared} {history : List Observation}
  {origin : CacheBackedSingleOpening.Origin ctx}

/-- Interpret a rectangular table in the original ordered native query. -/
def tableCube (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (table : Fin (2 ^ ctx.parameters.leftVariables.val) → Fin ctx.parameters.code.messageLength.val →
      Fin ctx.parameters.width.val → Goldilocks) :
    MatrixFold.Cube ctx.query.models.length → Fin ctx.parameters.width.val → Goldilocks :=
  let dimensions := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx world work view.prepared
  let length := SingleOpeningRectangularData.query_length ctx world work view.prepared
  QueryReindex.source (length.trans dimensions.1)
    (QueryRectangularNativeMeaning.source ctx.parameters (ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val) dimensions.2 table)

theorem fold_table (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (table : Fin (2 ^ ctx.parameters.leftVariables.val) → Fin ctx.parameters.code.messageLength.val →
      Fin ctx.parameters.width.val → Goldilocks) :
    (NativeGoldPackedFoldQuery.query ctx.parameters.width.val ctx.query.models).fold (tableCube view table) =
      matrixEvaluation (SingleOpeningRectangularData.left ctx world work view.prepared)
        (SingleOpeningRectangularData.right ctx world work view.prepared) table := by
  obtain ⟨query,read⟩ := QueryNativeInterpretationComplete.prepared ctx world work view.prepared
  have dimensions := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx world work view.prepared
  rw [←SingleOpeningFixedResponseData.left_native ctx world work view.prepared,
    ←SingleOpeningFixedResponseData.right_native ctx world work view.prepared]
  exact native_fold_source ctx.parameters ctx.query _ (SingleOpeningRectangularData.query_length ctx world work view.prepared)
    dimensions.1 dimensions.2 query read table

theorem claim_words_eq_fold (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (table : Fin (2 ^ ctx.parameters.leftVariables.val) → Fin ctx.parameters.code.messageLength.val →
      Fin ctx.parameters.width.val → Goldilocks)
    (agrees : SingleOpeningRectangularData.claimed ctx =
      matrixEvaluation (SingleOpeningRectangularData.left ctx world work view.prepared)
        (SingleOpeningRectangularData.right ctx world work view.prepared) table) :
    ctx.claimed.val.map goldValue =
      List.ofFn ((NativeGoldPackedFoldQuery.query ctx.parameters.width.val ctx.query.models).fold (tableCube view table)) := by
  rw [fold_table view table, ← agrees, claimed_words ctx world work view.prepared]

def cube (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin) (radius : ℕ) :
    MatrixFold.Cube ctx.query.models.length → Fin ctx.parameters.width.val → Goldilocks :=
  tableCube view (view.table radius)

theorem fold_cube (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin) (radius : ℕ) :
    (NativeGoldPackedFoldQuery.query ctx.parameters.width.val ctx.query.models).fold (cube view radius) =
      matrixEvaluation (SingleOpeningRectangularData.left ctx world work view.prepared) (SingleOpeningRectangularData.right ctx world work view.prepared)
        (view.table radius) :=
  fold_table view (view.table radius)

theorem wrong_value_iff (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin) (radius : ℕ) :
    (ctx.claimed.val.map goldValue ≠ List.ofFn ((NativeGoldPackedFoldQuery.query ctx.parameters.width.val ctx.query.models).fold (cube view radius))) ↔
      SingleOpeningRectangularData.claimed ctx ≠
        matrixEvaluation (SingleOpeningRectangularData.left ctx world work view.prepared) (SingleOpeningRectangularData.right ctx world work view.prepared) (view.table radius) := by
  rw [fold_cube,←claimed_words ctx world work view.prepared]
  exact List.ofFn_injective.ne_iff
theorem selected_log (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin) :
    SourceHistoryOwnerLog.selected history view.context ctx.root = view.log := by
  have root := (NativeGoldPcsOpeningChecks.prepared_parameters ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed
    ctx.opening ctx.fieldFuel world work view.prepared).2.2
  rw [←root]
  exact SourceHistoryOwnerLog.of_snapshot dummy history view.context work.root 0 view.log (view.snapshots 0)

theorem table_unique (left right : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin) (radius : ℕ) :
    left.table radius = right.table radius := by
  have sameContext : left.context = right.context := Option.some.inj (left.hashed.symm.trans right.hashed)
  have sameLog : left.log = right.log := by
    rw [←selected_log left,←selected_log right,sameContext]
  unfold SingleOpeningRectangularAcceptance.View.table
  rw [sameContext,sameLog]

theorem cube_unique (left right : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin) (radius : ℕ) :
    cube left radius = cube right radius := by
  unfold cube
  rw [table_unique left right radius]
  rfl

end View
end
end FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning
