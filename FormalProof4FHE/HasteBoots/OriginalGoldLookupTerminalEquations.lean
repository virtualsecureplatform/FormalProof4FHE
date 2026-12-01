module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues
@[expose] public section

/-! The original guard and accepted helper receipts supply the native terminal
sum equation, or an actual PCS event. Identity terminal alternatives retain
only wrong openings of the original factory tables. No terminal truth is assumed. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeExtensionFields (Goldilocks3)
open NativeFieldWire (goldExtensionValue)
open InputIndexedOracle (World)
open OracleProgram (run Program)
open OriginalGoldLookupFactors
noncomputable section

variable {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world lookup.body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sameHelper : ctx.helper = parameters bundle helperStage)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index)
    (program : Program A) (dummy : Digest)

-- The optional native getter cannot be replaced by an independent expected value.
include origin in
theorem claim_value
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (slot : ℕ) (claim : NativeScalarBatchVerifier.SubClaim) (getter : lookup.body.claims[slot]? = some claim) :
    ScalarChainHealing.value slot lookup.body.machine.state.expected = some (goldExtensionValue claim.expected) ∧
      claim.point = lookup.body.machine.completed.map (fun entry => entry.challenge) := by
  have output := OriginalGoldLookupRoundPrefix.output ctx world lookup.body origin computed
  rw [output,List.getElem?_map] at getter
  obtain ⟨expected,present,equal⟩ := Option.map_eq_some_iff.mp getter
  subst claim
  exact ⟨by simp only [ScalarChainHealing.value,present,Option.map_some],rfl⟩

def HelperCovered : Prop :=
  ∃ receipt : NativeGoldHelperVerification.Receipt Memory,
    lookup.helpers.receipts[index.val]? = some receipt ∧ receipt ∈ lookup.helpers.receipts ∧
    ctx.proof.roots.val[index.val]? = some receipt.call.root ∧
    ctx.proof.helperOpenings.val[index.val]? = some receipt.call.opening ∧
    OriginalGoldLookupHelperValues.Covered bundle helperStage program world dummy
      (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call)

private theorem evaluate_heq {n m : ℕ} (same : n = m)
    (point : Fin n → NativeGoldExtensionArithmetic.Word) (other : Fin m → NativeGoldExtensionArithmetic.Word)
    (points : List.ofFn point = List.ofFn other)
    (table : MatrixFold.Cube n → Goldilocks3) (otherTable : MatrixFold.Cube m → Goldilocks3)
    (tables : HEq table otherTable) :
    ExtensionQuery.evaluate n (fun i => goldExtensionValue (point i)) table =
      ExtensionQuery.evaluate m (fun i => goldExtensionValue (other i)) otherTable := by
  subst m
  cases tables
  rw [List.ofFn_injective points]

include sameHelper job in
theorem sum_terminal
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (values : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    ScalarChainHealing.value (2*index.val) lookup.body.machine.state.expected = some
      (ScalarNativeSourceHealing.truth ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices
        (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables)
        (fun _ => helperScalar bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2)
        (lookup.body.machine.completed.map (fun reader => reader.challenge))) ∨
      HelperCovered bundle helperStage ctx world lookup origin index program dummy := by
  have member := List.mem_of_getElem? job.view.checkedAt
  obtain ⟨receipt,atReceipt,receiptMember,root,opening,terminal,pointList,value,matched,outcome,_⟩ := values.2.2 job.view.checked member
  rw [job.view.ordinalEq] at atReceipt root opening
  rcases outcome with correct | covered
  · left
    have roots : receipt.call.root = helperRoot ctx origin index :=
      Option.some.inj (root.symm.trans (helperRoot_original ctx origin index))
    rw [roots] at correct
    have sameTable := helperScalar_eq_original bundle helperStage helper ctx origin sameHelper index job dummy (run program world).run.2
    have evaluated := evaluate_heq (helper_rows bundle helperStage ctx origin sameHelper index job).symm
      job.view.point terminal.point (job.view.pointEq.trans pointList.symm) _ _ sameTable
    have evidence := (NativeSharedLookupGuard.guard_spec _ _ _ _ _ origin.guarded).checked job.view.checked member
    have getter := evidence.sum
    rw [job.view.ordinalEq] at getter
    have actual := claim_value ctx world lookup origin computed (2*index.val) job.view.checked.sumClaim getter
    have identity := claim_value ctx world lookup origin computed (2*index.val+1) job.view.checked.identityClaim job.view.claimAt
    have point : lookup.body.machine.completed.map (fun entry => entry.challenge) = List.ofFn job.view.point :=
      identity.2.symm.trans job.view.claimPoint
    rw [actual.1,point]
    apply congrArg some
    rw [ScalarNativeSourceHealing.truth,List.map_ofFn,Function.comp_def,ScalarLookupExpression.sum_terminal]
    exact correct.trans evaluated.symm
  · exact Or.inr ⟨receipt,atReceipt,receiptMember,root,opening,covered⟩

def Wrong (history : List Observation) : Prop :=
  LookupIdentityCausalReduction.Wrong (helperPadding := 0) job.view
    (fun column => sourceAt bundle sourceStage ctx origin roles dummy history (job.slots.slot column))
    (helperAt bundle helperStage helper ctx origin sameHelper index dummy history)

theorem partial_terminal
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    :
    ScalarChainHealing.value (2*index.val+1) lookup.body.machine.state.expected = some
      (ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
        (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables)
        (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)
        (lookup.body.machine.completed.map (fun reader => reader.challenge))) ∨
      Wrong bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy (run program world).run.2 := by
  rcases LookupNativeTerminal.partial_or_wrong (padding := origin.padding) (helperPadding := 0)
    job.view.eqPoint job.view.point job.view.shape (origin.ready.jobs.get index).tag.request.terminal.logicalLength
    job.view.shift job.view.enough (origin.ready.jobs.get index).tag.request.table job.view.producer.selection
    (origin.ready.jobs.get index).output job.view.produced job.view.inputs job.view.checked.helper
    job.view.checked.identityClaim.expected job.view.terminal
    (fun column => sourceAt bundle sourceStage ctx origin roles dummy (run program world).run.2 (job.slots.slot column))
    (helperAt bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2) with truthful | wrong
  · left
    have actual := claim_value ctx world lookup origin computed (2*index.val+1) job.view.checked.identityClaim job.view.claimAt
    rw [actual.1,←actual.2,job.view.claimPoint]
    exact congrArg some truthful
  · exact Or.inr wrong

theorem full_terminal
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val)
    :
    ScalarChainHealing.value (2*index.val+1) lookup.body.machine.state.expected = some
      (ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
        (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables)
        (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)
        (lookup.body.machine.completed.map (fun reader => reader.challenge))) ∨
      Wrong bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy (run program world).run.2 := by
  have fullLength : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val =
      2^(NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) := by rwa [←job.view.dimension]
  rcases LookupNativeTerminal.full_or_wrong (padding := origin.padding) (helperPadding := 0)
    job.view.eqPoint job.view.point job.view.shape (origin.ready.jobs.get index).tag.request.terminal.logicalLength
    job.view.shift fullLength (origin.ready.jobs.get index).tag.request.table job.view.producer.selection
    (origin.ready.jobs.get index).output job.view.produced job.view.inputs job.view.checked.helper
    job.view.checked.identityClaim.expected job.view.terminal
    (fun column => sourceAt bundle sourceStage ctx origin roles dummy (run program world).run.2 (job.slots.slot column))
    (helperAt bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2) with truthful | wrong
  · left
    have actual := claim_value ctx world lookup origin computed (2*index.val+1) job.view.checked.identityClaim job.view.claimAt
    rw [actual.1,←actual.2,job.view.claimPoint]
    exact congrArg some truthful
  · exact Or.inr wrong


end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations
