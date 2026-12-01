module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst
@[expose] public section

/-! Actual original source and helper receipts supply the scalar values used
by each native identity guard. Scalar truth does not assert equality of an
entire coefficient row; the original post-map and every raw alias are retained. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeExtensionFields (Goldilocks3 goldilocksBasis)
open NativeFieldWire (goldExtensionValue)
open InputIndexedOracle (World)
open OracleProgram (run Program)
open OriginalGoldLookupFactors
noncomputable section

variable {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage)
    (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world lookup.body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sameHelper : ctx.helper = parameters bundle helperStage)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index)
    (program : Program A) (dummy : Digest)

theorem columns
    (values : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after) :
    ∀ column : Fin (origin.ready.jobs.get index).tag.request.columns,
      OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst bundle sourceStage original program world dummy ctx lookup after
        (job.slots.slot column) (List.ofFn (job.view.inputs column)) := by
  obtain ⟨other,jobs⟩ := values.2
  have same := LookupScalarTrace.origin_unique origin other
  subst other
  obtain ⟨actual,verified⟩ := jobs index
  have slots : actual.slots.slot = job.slots.slot := by
    funext column
    apply Fin.ext
    exact congrFun (List.ofFn_injective (actual.slots.ordered.trans job.slots.ordered.symm)) column
  have checked : actual.view.checked = job.view.checked := Option.some.inj (actual.view.checkedAt.symm.trans job.view.checkedAt)
  have rows := List.ofFn_injective (actual.view.inputsEq.trans ((congrArg NativeSharedLookupGuard.Checked.values checked).trans job.view.inputsEq.symm))
  intro column
  have selected := verified column
  rw [slots,congrFun rows column] at selected
  exact selected

def SourceCovered (column : Fin (origin.ready.jobs.get index).tag.request.columns) : Prop :=
  ∃ receipt : NativeDeferredBatchVerification.Receipt Memory,
    receipt ∈ after.receipts ∧ receipt.call.oracle.parameters = parameters bundle sourceStage ∧
    receipt.call.oracle.root = (ctx.registry.val.get (job.slots.slot column)).root ∧
    ∃ terminal : ConstructedGoldNativeScalarOpening.Terminal bundle sourceStage receipt.work,
      terminal.rawPoint = lookup.body.terminal.point ∧ terminal.rawQuery = lookup.body.terminal.pulled ∧
      ctx.proof.sources.val[(job.slots.slot column).val]? = some terminal.received ∧
      terminal.received.val = List.ofFn (job.view.inputs column) ∧
      OriginalGoldLookupScalarValues.Covered bundle sourceStage program world dummy
        (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)

private theorem evaluate_heq {n m : ℕ} (same : n = m)
    (point : Fin n → Goldilocks3) (other : Fin m → Goldilocks3)
    (points : List.ofFn point = List.ofFn other)
    (table : MatrixFold.Cube n → Goldilocks3) (otherTable : MatrixFold.Cube m → Goldilocks3)
    (tables : HEq table otherTable) :
    ExtensionQuery.evaluate n point table = ExtensionQuery.evaluate m other otherTable := by
  subst m
  cases tables
  rw [List.ofFn_injective points]

theorem source
    (values : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after)
    (column : Fin (origin.ready.jobs.get index).tag.request.columns) :
    PaddedExtension.element goldilocksBasis
      ((ExtensionLookupTerminal.sourceQuery goldilocksBasis (NativeScalarQueryShape.checked_power _ _ _ job.view.shape)
        (fun i => goldExtensionValue (job.view.point i))).finish
        (fun lane => NativeFieldRepresentation.goldValue (job.view.inputs column lane))) =
      some (ExtensionQuery.evaluate _ (fun i => goldExtensionValue (job.view.point i))
        (sourceScalar bundle sourceStage ctx origin roles index job dummy (run program world).run.2 (job.slots.slot column))) ∨
      SourceCovered bundle sourceStage ctx world lookup after origin index job program dummy column := by
  obtain ⟨receipt,member,params,root,terminal,pointEq,queryEq,rowAt,rowEq,outcome,_⟩ :=
    columns bundle sourceStage original ctx world lookup after origin index job program dummy values column
  rcases outcome with correct | covered
  · left
    have padding := padding_eq_one bundle sourceStage ctx origin roles original
    have rows := source_rows bundle sourceStage ctx origin roles (job.slots.slot column)
    have dimensions : NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables =
        2+(parameters bundle sourceStage).numVariables.val := by
      rw [padding,rows]
      rfl
    have points : List.ofFn (fun i => goldExtensionValue (job.view.point i)) = List.ofFn terminal.pointValue := by
      calc
        List.ofFn (fun i => goldExtensionValue (job.view.point i)) = (List.ofFn job.view.point).map goldExtensionValue := by
          simp only [List.map_ofFn,Function.comp_def]
        _ = terminal.rawPoint.map goldExtensionValue := congrArg (List.map goldExtensionValue) (job.view.pointEq.trans pointEq.symm)
        _ = List.ofFn terminal.pointValue := ConstructedGoldNativeScalarSource.point_values _ _ _
    have sameTable := sourceScalar_eq_original bundle sourceStage ctx origin roles index job original dummy (run program world).run.2 (job.slots.slot column)
    have evaluated := evaluate_heq dimensions _ _ points _ _ sameTable
    rw [root] at correct
    have native := (NativeSharedLookupGuard.guard_spec _ _ _ _ _ origin.guarded).query
    rw [origin.width,←job.view.pointEq] at native
    have projected := congrArg (Option.map goldExtensionValue) terminal.projected
    rw [queryEq,rowEq] at projected
    have moved : (NativeGoldPostMap.project (3+origin.padding) lookup.body.terminal.pulled.post
        (List.ofFn (job.view.inputs column))).map goldExtensionValue = some (goldExtensionValue terminal.output) := by
      have width : 3+origin.padding = 4 := by omega
      have moved := congrArg (fun width : ℕ => (NativeGoldPostMap.project width lookup.body.terminal.pulled.post
        (List.ofFn (job.view.inputs column))).map goldExtensionValue) width
      exact moved.trans (by simpa only [Option.map_some] using projected)
    have decoder := NativeGoldScalarQueryMeaning.scalarQuery_project_value lookup.body.sourceVariables (List.ofFn job.view.point) job.view.shape (job.view.inputs column)
    rw [native,Option.bind_some,moved,LookupTerminalDecoding.fullPoint_ofFn] at decoder
    exact decoder.symm.trans (congrArg some (correct.trans evaluated.symm))
  · exact Or.inr ⟨receipt,member,params,root,terminal,pointEq,queryEq,rowAt,rowEq,covered⟩

include sameHelper job in
theorem helper_value
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (values : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    goldExtensionValue job.view.checked.helper = ExtensionQuery.evaluate _ (fun i => goldExtensionValue (job.view.point i))
      (helperScalar bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2) ∨
      OriginalGoldLookupTerminalEquations.HelperCovered bundle helperStage ctx world lookup origin index program dummy := by
  rcases OriginalGoldLookupTerminalEquations.sum_terminal bundle helperStage helper ctx world lookup origin sameHelper index job program dummy computed values with truthful | covered
  · left
    have evidence := (NativeSharedLookupGuard.guard_spec _ _ _ _ _ origin.guarded).checked job.view.checked (List.mem_of_getElem? job.view.checkedAt)
    have getter := evidence.sum
    rw [job.view.ordinalEq] at getter
    have sumValue := OriginalGoldLookupTerminalEquations.claim_value ctx world lookup origin computed _ _ getter
    have identity := OriginalGoldLookupTerminalEquations.claim_value ctx world lookup origin computed _ _ job.view.claimAt
    rw [sumValue.1,←identity.2,job.view.claimPoint,ScalarNativeSourceHealing.truth,List.map_ofFn,Function.comp_def,
      ScalarLookupExpression.sum_terminal,Option.some.injEq] at truthful
    have matched := SingleHelperNativeValue.matched_value _ _ evidence.matched
    exact matched.symm.trans truthful
  · exact Or.inr covered

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues
