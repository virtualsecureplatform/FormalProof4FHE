module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix
@[expose] public section

/-! Actual native lookup healing rounds yield agreement with the original
factor-derived polynomial. All ordered messages, claim getters, native prior
points and degree metadata are recovered, rather than supplied certificates. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots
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

variable (bundle : Bundle) (sourceStage helperStage : Stage)
    (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (body : NativeSharedLookupBody.Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sameHelper : ctx.helper = parameters bundle helperStage)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index) (dummy : Digest) (history : List Observation)

def sumHealing (reader : NativeScalarBatchVerifier.CompletedRound) : Prop :=
  ScalarChainHealing.Healing
    (ScalarNativeSourceHealing.truth ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (fun _ => helperScalar bundle helperStage helper ctx origin sameHelper index dummy history))
    (2*index.val) (body.machine.completed.take reader.packet.round.val) reader

def partialHealing (reader : NativeScalarBatchVerifier.CompletedRound) : Prop :=
  ScalarChainHealing.Healing
    (ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history))
    (2*index.val+1) (body.machine.completed.take reader.packet.round.val) reader

def fullHealing (reader : NativeScalarBatchVerifier.CompletedRound) : Prop :=
  ScalarChainHealing.Healing
    (ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history))
    (2*index.val+1) (body.machine.completed.take reader.packet.round.val) reader

private theorem agreement {Factor Term : Type} [Fintype Term] (ctx : Context (Vector Opening)) (world : World)
    (body : NativeSharedLookupBody.Bound) (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (reader : NativeScalarBatchVerifier.CompletedRound) (member : reader ∈ body.machine.completed)
    (n : ℕ) (count : body.machine.completed.length = n)
    (arity : Term → ℕ) (coefficient : Term → Goldilocks3) (indices : (term : Term) → Fin (arity term) → Factor)
    (tables : Factor → MatrixFold.Cube n → Goldilocks3) (slot : ℕ) (info : NativeScalarBatchWire.Info)
    (infoAt : origin.ready.statement.infos.val[slot]? = some info)
    (bounded : ∀ term, arity term ≤ info.maxMultiplicands.val)
    (healing : ScalarChainHealing.Healing (ScalarNativeSourceHealing.truth arity coefficient indices n tables)
      slot (body.machine.completed.take reader.packet.round.val) reader) :
    ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[slot]? = some message ∧
      ∃ width : message.evaluations.val.length = info.maxMultiplicands.val+1,
        let sent := NativeGoldInterpolationPolynomial.polynomial info.maxMultiplicands.val message.evaluations.val width
        let correct := ScalarNativeSourceHealing.honest arity coefficient indices n tables (prior body reader)
        sent.natDegree ≤ info.maxMultiplicands.val ∧ correct.natDegree ≤ info.maxMultiplicands.val ∧
          sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge) := by
  have actual := (OriginalGoldLookupRoundPrefix.protocol ctx world body computed).2 origin reader member
  have position := (List.getElem?_eq_some_iff.mp infoAt).1
  have infoCount := actual.meaning.2.2.2.1
  have priorCount := actual.meaning.1
  have nextCount := actual.meaning.2.1
  have messageCount := actual.meaning.2.2.1
  have messageBound : slot < reader.packet.messages.val.length := by omega
  have priorBound : slot < reader.priorExpected.length := by omega
  have nextBound : slot < reader.expected.length := by omega
  let message := reader.packet.messages.val[slot]'messageBound
  let previous := reader.priorExpected[slot]'priorBound
  let next := reader.expected[slot]'nextBound
  have messageAt : reader.packet.messages.val[slot]? = some message := List.getElem?_eq_getElem messageBound
  have previousAt : reader.priorExpected[slot]? = some previous := List.getElem?_eq_getElem priorBound
  have nextAt : reader.expected[slot]? = some next := List.getElem?_eq_getElem nextBound
  have beforeLength := actual.priorCount
  simp only [prior,List.length_map] at beforeLength
  have pending : (body.machine.completed.take reader.packet.round.val).length < n := by
    rw [beforeLength,←count]
    exact actual.ordinal
  refine ⟨message,messageAt,?_⟩
  exact ScalarNativeSourceHealing.healing_root arity coefficient indices n tables origin.ready.statement reader actual.meaning
    (body.machine.completed.take reader.packet.round.val) pending slot info message previous next infoAt messageAt previousAt nextAt bounded healing

include job in
theorem sum_root (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (reader : NativeScalarBatchVerifier.CompletedRound) (member : reader ∈ body.machine.completed)
    (healing : sumHealing bundle helperStage helper ctx world body origin sameHelper index dummy history reader) :
    ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val]? = some message ∧
      ∃ width : message.evaluations.val.length = (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val+1,
        let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val message.evaluations.val width
        let correct := sumPolynomial bundle helperStage helper ctx origin sameHelper index dummy history reader
        sent.natDegree ≤ (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧
          sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge) := by
  exact agreement ctx world body origin computed reader member _
    (OriginalGoldLookupRoundPrefix.round_count ctx world body origin computed index job) ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices (fun _ => helperScalar bundle helperStage helper ctx origin sameHelper index dummy history)
    (2*index.val) _ (grammar ctx origin index).1 (LookupScalarGrammar.sum_arity origin.geometry.geometry.1) healing

theorem partial_root (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (reader : NativeScalarBatchVerifier.CompletedRound) (member : reader ∈ body.machine.completed)
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val ≠ 2^origin.geometry.geometry.1.val)
    (healing : partialHealing bundle sourceStage helperStage helper ctx world body origin roles sameHelper index job dummy history reader) :
    ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
      ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
        let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
        let correct := partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history reader
        sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
          sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge) := by
  exact agreement ctx world body origin computed reader member _
    (OriginalGoldLookupRoundPrefix.round_count ctx world body origin computed index job) ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history)
    (2*index.val+1) _ (grammar ctx origin index).2 (LookupScalarGrammar.partial_arity _ _ branch) healing

theorem full_root (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (reader : NativeScalarBatchVerifier.CompletedRound) (member : reader ∈ body.machine.completed)
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val)
    (healing : fullHealing bundle sourceStage helperStage helper ctx world body origin roles sameHelper index job dummy history reader) :
    ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
      ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
        let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
        let correct := fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history reader
        sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
          sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge) := by
  exact agreement ctx world body origin computed reader member _
    (OriginalGoldLookupRoundPrefix.round_count ctx world body origin computed index job) ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history)
    (2*index.val+1) _ (grammar ctx origin index).2 (LookupScalarGrammar.full_arity _ _ branch) healing
private theorem healer (ctx : Context (Vector Opening)) (world : World) (body : NativeSharedLookupBody.Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (truth : List NativeGoldExtensionArithmetic.Word → Goldilocks3) (slot : ℕ)
    (initial : ScalarChainHealing.value slot origin.ready.statement.claims.val ≠ some (truth []))
    (terminal : ScalarChainHealing.value slot body.machine.state.expected = some (truth (body.machine.completed.map (fun reader => reader.challenge)))) :
    ∃ reader ∈ body.machine.completed, ScalarChainHealing.Healing truth slot (body.machine.completed.take reader.packet.round.val) reader := by
  have chain := OriginalGoldLookupRoundPrefix.chain ctx world body origin computed
  rcases ScalarChainHealing.false_or_healing _ _ _ _ chain truth slot initial with impossible | found
  · exact (impossible terminal).elim
  · obtain ⟨before,reader,after,parts,healing⟩ := found
    have ordinal := ScalarCompletedPrefix.ordinal _ _ _ _ chain before reader after parts
    have taken : body.machine.completed.take reader.packet.round.val = before := by rw [parts,ordinal]; simp
    refine ⟨reader,?_,?_⟩
    · rw [parts]
      exact List.mem_append_right _ List.mem_cons_self
    · rw [taken]
      exact healing

include job in
theorem sum_false_to_true
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (initial : ScalarChainHealing.value (2*index.val) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (fun _ => helperScalar bundle helperStage helper ctx origin sameHelper index dummy history)) []))
    (terminal : ScalarChainHealing.value (2*index.val) body.machine.state.expected = some
      ((ScalarNativeSourceHealing.truth ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (fun _ => helperScalar bundle helperStage helper ctx origin sameHelper index dummy history)) (body.machine.completed.map (fun reader => reader.challenge)))) :
    ∃ reader ∈ body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val message.evaluations.val width
          let correct := sumPolynomial bundle helperStage helper ctx origin sameHelper index dummy history reader
          sent.natDegree ≤ (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge) := by
  obtain ⟨reader,member,healing⟩ := healer ctx world body origin computed _ (2*index.val) initial terminal
  refine ⟨reader,member,?_⟩
  exact sum_root bundle helperStage helper ctx world body origin sameHelper index job dummy history computed reader member healing

theorem partial_false_to_true
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val ≠ 2^origin.geometry.geometry.1.val)
    (initial : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history)) []))
    (terminal : ScalarChainHealing.value (2*index.val+1) body.machine.state.expected = some
      ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history)) (body.machine.completed.map (fun reader => reader.challenge)))) :
    ∃ reader ∈ body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge) := by
  obtain ⟨reader,member,healing⟩ := healer ctx world body origin computed _ (2*index.val+1) initial terminal
  refine ⟨reader,member,?_⟩
  exact partial_root bundle sourceStage helperStage helper ctx world body origin roles sameHelper index job dummy history computed reader member branch healing

theorem full_false_to_true
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val)
    (initial : ScalarChainHealing.value (2*index.val+1) origin.ready.statement.claims.val ≠ some ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history)) []))
    (terminal : ScalarChainHealing.value (2*index.val+1) body.machine.state.expected = some
      ((ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
      (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history)) (body.machine.completed.map (fun reader => reader.challenge)))) :
    ∃ reader ∈ body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge) := by
  obtain ⟨reader,member,healing⟩ := healer ctx world body origin computed _ (2*index.val+1) initial terminal
  refine ⟨reader,member,?_⟩
  exact full_root bundle sourceStage helperStage helper ctx world body origin roles sameHelper index job dummy history computed reader member branch healing


end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots
