module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing
@[expose] public section

/-! False original identity equations yield an actual received/factory
polynomial agreement or PCS coverage on an original source/helper receipt.
Native terminal truth and scalar post-map meaning are derived internally. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing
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
    (original : ConstructedGoldNativeScalarSource.Original sourceStage)
    (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world lookup.body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sameHelper : ctx.helper = parameters bundle helperStage)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index) (dummy : Digest) (program : OracleProgram.Program A)

theorem partial_root_or_covered
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val ≠ 2^origin.geometry.geometry.1.val)
    (initial : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)) []))
    (sources : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after)
    (helpers : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupIdentityValues.Covered bundle sourceStage helperStage ctx world lookup after origin index job program dummy := by
  rcases OriginalGoldLookupIdentityValues.partial_terminal bundle sourceStage helperStage original helper ctx world lookup after origin roles sameHelper index job program dummy computed sources helpers with terminal | covered
  · exact Or.inl (OriginalGoldLookupHealingRoots.partial_false_to_true bundle sourceStage helperStage helper ctx world lookup.body origin roles sameHelper index job dummy (run program world).run.2 computed branch initial terminal)
  · exact Or.inr covered

theorem full_root_or_covered
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val)
    (initial : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)) []))
    (sources : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after)
    (helpers : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupIdentityValues.Covered bundle sourceStage helperStage ctx world lookup after origin index job program dummy := by
  rcases OriginalGoldLookupIdentityValues.full_terminal bundle sourceStage helperStage original helper ctx world lookup after origin roles sameHelper index job program dummy computed branch sources helpers with terminal | covered
  · exact Or.inl (OriginalGoldLookupHealingRoots.full_false_to_true bundle sourceStage helperStage helper ctx world lookup.body origin roles sameHelper index job dummy (run program world).run.2 computed branch initial terminal)
  · exact Or.inr covered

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
      OriginalGoldLookupIdentityValues.Covered bundle sourceStage helperStage ctx world lookup after origin index job program dummy) ∧
  (∀ (_ : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val) (_ : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables) (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2)) [])),
      (∃ reader ∈ lookup.body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
      OriginalGoldLookupIdentityValues.Covered bundle sourceStage helperStage ctx world lookup after origin index job program dummy)

theorem consequences
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound lookup.body))
    (sources : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after)
    (helpers : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    Consequences bundle sourceStage helperStage helper ctx world lookup after origin roles sameHelper index job dummy program := by
  exact ⟨fun initial => OriginalGoldLookupAcceptedHealing.sum_root_or_covered bundle helperStage helper ctx world lookup origin sameHelper index job dummy program computed initial helpers,
    fun branch initial => partial_root_or_covered bundle sourceStage helperStage original helper ctx world lookup after origin roles sameHelper index job dummy program computed branch initial sources helpers,
    fun branch initial => full_root_or_covered bundle sourceStage helperStage original helper ctx world lookup after origin roles sameHelper index job dummy program computed branch initial sources helpers⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing
