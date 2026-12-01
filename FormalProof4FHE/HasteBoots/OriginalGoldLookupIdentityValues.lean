module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues
@[expose] public section

/-! The original native identity check is truthful at the actual scalar
terminal, or a selected original source/helper receipt has existing PCS
coverage. No coefficient-row truth or abstract wrong-opening event is assumed. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues
open scoped BigOperators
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

def Covered : Prop :=
  (∃ column : Fin (origin.ready.jobs.get index).tag.request.columns,
    OriginalGoldLookupJobValues.SourceCovered bundle sourceStage ctx world lookup after origin index job program dummy column) ∨
  OriginalGoldLookupTerminalEquations.HelperCovered bundle helperStage ctx world lookup origin index program dummy

private theorem terminal_value
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (sources : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after)
    (helpers : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    ExtensionLookupIdentity.terminal (fun i => goldExtensionValue (job.view.eqPoint i)) (fun i => goldExtensionValue (job.view.point i))
      (goldExtensionValue (origin.ready.jobs.get index).output.r)
      (∑ column, goldExtensionValue (origin.ready.jobs.get index).output.y ^ column.val *
        ExtensionQuery.evaluate _ (fun i => goldExtensionValue (job.view.point i))
          (sourceScalar bundle sourceStage ctx origin roles index job dummy (run program world).run.2 (job.slots.slot column)))
      (ExtensionQuery.evaluate _ (fun i => goldExtensionValue (job.view.point i))
        (helperScalar bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2))
      (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val job.view.enough =
        goldExtensionValue job.view.checked.identityClaim.expected ∨
    Covered bundle sourceStage helperStage ctx world lookup after origin index job program dummy := by
  classical
  by_cases failed : ∃ column, OriginalGoldLookupJobValues.SourceCovered bundle sourceStage ctx world lookup after origin index job program dummy column
  · exact Or.inr (Or.inl failed)
  rcases OriginalGoldLookupJobValues.helper_value bundle helperStage helper ctx world lookup origin sameHelper index job program dummy computed helpers with helperValue | covered
  · left
    obtain ⟨weights,rawWeights,powers⟩ := LookupTerminalDecoding.produced_vector _ _ _ _ job.view.produced
    have passed := job.view.terminal
    rw [rawWeights] at passed
    obtain ⟨decoded,decodedAt,checked⟩ := LookupTerminalDecoding.checked_decodes job.view.eqPoint job.view.point job.view.shape
      (origin.ready.jobs.get index).tag.request.terminal.logicalLength job.view.shift job.view.enough
      (origin.ready.jobs.get index).output.r job.view.inputs weights job.view.checked.helper job.view.checked.identityClaim.expected passed
    have decodedTruth (column : Fin (origin.ready.jobs.get index).tag.request.columns) :
        decoded column = ExtensionQuery.evaluate _ (fun i => goldExtensionValue (job.view.point i))
          (sourceScalar bundle sourceStage ctx origin roles index job dummy (run program world).run.2 (job.slots.slot column)) := by
      rcases OriginalGoldLookupJobValues.source bundle sourceStage original ctx world lookup after origin roles index job program dummy sources column with correct | covered
      · exact Option.some.inj ((decodedAt column).symm.trans correct)
      · exact (failed ⟨column,covered⟩).elim
    simpa only [powers,decodedTruth,helperValue] using checked
  · exact Or.inr (Or.inr covered)

theorem partial_terminal
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (sources : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after)
    (helpers : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    ScalarChainHealing.value (2*index.val+1) lookup.body.machine.state.expected = some
      (ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
        (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables)
        (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)
        (lookup.body.machine.completed.map (fun reader => reader.challenge))) ∨
      Covered bundle sourceStage helperStage ctx world lookup after origin index job program dummy := by
  rcases terminal_value bundle sourceStage helperStage original helper ctx world lookup after origin roles sameHelper index job program dummy computed sources helpers with truthful | covered
  · left
    have actual := OriginalGoldLookupTerminalEquations.claim_value ctx world lookup origin computed _ _ job.view.claimAt
    rw [actual.1,←actual.2,job.view.claimPoint]
    apply congrArg some
    rw [ScalarNativeSourceHealing.truth,List.map_ofFn,Function.comp_def,partialFactors,LookupIdentityCausalReduction.partialTables,
      ScalarLookupExpression.packed_partial_terminal goldilocksBasis
        (NativeScalarQueryShape.checked_power _ _ _ job.view.shape) _ _ _ _ _ _ _ job.view.enough]
    have sourcesEq (column : Fin (origin.ready.jobs.get index).tag.request.columns) :
        sourceScalar bundle sourceStage ctx origin roles index job dummy (run program world).run.2 (job.slots.slot column) =
          (fun cell => (algebraMap NativeFields.Goldilocks Goldilocks3)
            (LookupSourceFlattening.flatten (NativeScalarQueryShape.checked_power _ _ _ job.view.shape)
              (sourceAt bundle sourceStage ctx origin roles dummy (run program world).run.2 (job.slots.slot column)) cell)) := by
      rfl
    have helperEq : helperScalar bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 =
        (fun cell => PaddedExtension.decode (padding := 0) goldilocksBasis
          (helperAt bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 cell)) := by
      rfl
    simp only [sourcesEq,helperEq] at truthful
    simpa only [LookupSourceFlattening.sourceTruth_eq_evaluate] using truthful.symm
  · exact Or.inr covered

private theorem full_count {n : ℕ} (eqPoint point : Fin n → Goldilocks3) (r sources helpers : Goldilocks3)
    (count : ℕ) (enough : count ≤ 2^n) (same : count = 2^n) :
    ExtensionLookupIdentity.terminal eqPoint point r sources helpers count enough =
      ExtensionLookupIdentity.terminal eqPoint point r sources helpers (2^n) (Nat.le_refl _) := by
  subst count
  rfl

theorem full_terminal
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val)
    (sources : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after)
    (helpers : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    ScalarChainHealing.value (2*index.val+1) lookup.body.machine.state.expected = some
      (ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
        (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables)
        (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)
        (lookup.body.machine.completed.map (fun reader => reader.challenge))) ∨
      Covered bundle sourceStage helperStage ctx world lookup after origin index job program dummy := by
  rcases terminal_value bundle sourceStage helperStage original helper ctx world lookup after origin roles sameHelper index job program dummy computed sources helpers with truthful | covered
  · left
    have fullLength : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val =
        2^(NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) := by rwa [←job.view.dimension]
    rw [full_count _ _ _ _ _ _ _ fullLength] at truthful
    have actual := OriginalGoldLookupTerminalEquations.claim_value ctx world lookup origin computed _ _ job.view.claimAt
    rw [actual.1,←actual.2,job.view.claimPoint]
    apply congrArg some
    rw [ScalarNativeSourceHealing.truth,List.map_ofFn,Function.comp_def,fullFactors,LookupIdentityCausalReduction.fullTables,
      ScalarLookupExpression.packed_full_terminal goldilocksBasis]
    have sourcesEq (column : Fin (origin.ready.jobs.get index).tag.request.columns) :
        sourceScalar bundle sourceStage ctx origin roles index job dummy (run program world).run.2 (job.slots.slot column) =
          (fun cell => (algebraMap NativeFields.Goldilocks Goldilocks3)
            (LookupSourceFlattening.flatten (NativeScalarQueryShape.checked_power _ _ _ job.view.shape)
              (sourceAt bundle sourceStage ctx origin roles dummy (run program world).run.2 (job.slots.slot column)) cell)) := by
      rfl
    have helperEq : helperScalar bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 =
        (fun cell => PaddedExtension.decode (padding := 0) goldilocksBasis
          (helperAt bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 cell)) := by
      rfl
    simp only [sourcesEq,helperEq] at truthful
    simpa only [LookupSourceFlattening.sourceTruth_eq_evaluate] using truthful.symm
  · exact Or.inr covered

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues
