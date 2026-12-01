module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations
@[expose] public section

/-! False original equations in an accepted native lookup yield actual
polynomial agreement, or precise original opening alternatives. Terminal truth
is recovered from the native guard and retained helper receipts. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeExtensionFields (Goldilocks3)
open NativeFieldWire (goldExtensionValue)
open InputIndexedOracle (World)
open OracleProgram (run)
open OriginalGoldLookupFactors
noncomputable section

variable {A Memory : Type}

variable (bundle : Bundle) (sourceStage helperStage : Stage)
    (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world lookup.body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sameHelper : ctx.helper = parameters bundle helperStage)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index) (dummy : Digest) (program : OracleProgram.Program A)

include job in
theorem sum_root_or_covered
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (initial : ScalarChainHealing.value (2*index.val) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (fun _ => helperScalar bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2)) []))
    (values : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val message.evaluations.val width
          let correct := sumPolynomial bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupTerminalEquations.HelperCovered bundle helperStage ctx world lookup origin index program dummy := by
  rcases OriginalGoldLookupTerminalEquations.sum_terminal bundle helperStage helper ctx world lookup origin sameHelper index job program dummy computed values with terminal | covered
  · exact Or.inl (OriginalGoldLookupHealingRoots.sum_false_to_true bundle helperStage helper ctx world lookup.body origin sameHelper index job dummy (run program world).run.2 computed initial terminal)
  · exact Or.inr covered

theorem partial_root_or_wrong
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val ≠ 2^origin.geometry.geometry.1.val)
    (initial : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)) [])) :
    (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupTerminalEquations.Wrong bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy (run program world).run.2 := by
  rcases OriginalGoldLookupTerminalEquations.partial_terminal bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job program dummy computed with terminal | wrong
  · exact Or.inl (OriginalGoldLookupHealingRoots.partial_false_to_true bundle sourceStage helperStage helper ctx world lookup.body origin roles sameHelper index job dummy (run program world).run.2 computed branch initial terminal)
  · exact Or.inr wrong

theorem full_root_or_wrong
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val)
    (initial : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)) [])) :
    (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupTerminalEquations.Wrong bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy (run program world).run.2 := by
  rcases OriginalGoldLookupTerminalEquations.full_terminal bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job program dummy computed branch with terminal | wrong
  · exact Or.inl (OriginalGoldLookupHealingRoots.full_false_to_true bundle sourceStage helperStage helper ctx world lookup.body origin roles sameHelper index job dummy (run program world).run.2 computed branch initial terminal)
  · exact Or.inr wrong

def Consequences : Prop :=
  (∀ (_ : ScalarChainHealing.value (2*index.val) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (fun _ => helperScalar bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2)) [])),
      (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val message.evaluations.val width
          let correct := sumPolynomial bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupTerminalEquations.HelperCovered bundle helperStage ctx world lookup origin index program dummy) ∧
  (∀ (_ : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val ≠ 2^origin.geometry.geometry.1.val) (_ : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)) [])),
      (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupTerminalEquations.Wrong bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy (run program world).run.2) ∧
  (∀ (_ : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val) (_ : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)) [])),
      (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupTerminalEquations.Wrong bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy (run program world).run.2)

theorem consequences
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (values : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    Consequences bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy program := by
  exact ⟨fun initial => sum_root_or_covered bundle helperStage helper ctx world lookup origin sameHelper index job dummy program computed initial values,
    fun branch initial => partial_root_or_wrong bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy program computed branch initial,
    fun branch initial => full_root_or_wrong bundle sourceStage helperStage helper ctx world lookup origin roles sameHelper index job dummy program computed branch initial⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing
