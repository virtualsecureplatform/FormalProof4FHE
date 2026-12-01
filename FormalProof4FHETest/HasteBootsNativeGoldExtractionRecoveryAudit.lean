module
import all FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldExtractionObligationsAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.original

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.expression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.expression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.false_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.false_relation

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.matching

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.Algebraic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.Algebraic

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.algebraic_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.algebraic_transport

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.initialized

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.original
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.expression
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.false_relation
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.expression,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend_index,
     ``FormalProof4FHE.HasteBoots.FlatMatrixFold.index_succ_val]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.matching
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.public_values,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_fold,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_extend]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.Algebraic
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery.EqualityMiss,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery.FirstHiding,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.RootEvent,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.original]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.matching,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.terminal,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.false_relation,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.algebraic_transport]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldMatrixWeights.QueryValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.SourceIdentity,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.Recovery,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.Terminal,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.Crossing,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.RootEvent,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized algebraic recovery assumes an independent source, polynomial, geometry, draw, chain, terminal, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "deterministic recovery must not assume independent uniform adaptive transcript coins"

namespace NativeGoldExtractionRecoveryCases
open FormalProof4FHE.HasteBoots
open NativeGoldExtractionEventCases
open NativeGoldExtractionRecovery
example : original (context 0) (work 0) (candidate 0) ⟨0,by decide⟩ 7 ⟨3,by decide⟩ = 31 := by decide +kernel
example : original (context 0) (work 0) (candidate 0) ⟨0,by decide⟩ 8 ⟨3,by decide⟩ = 0 := by decide +kernel
example : original (context 0) (work 0) (candidate 0) ⟨1,by decide⟩ 0 ⟨0,by decide⟩ = 1 ∧
    original (context 0) (work 0) (candidate 0) ⟨2,by decide⟩ 0 ⟨0,by decide⟩ = 0 := by decide +kernel
private def plain : NativeGoldPackedShape.Shape :=
  ⟨3,4,3,⟨[(1,⟨[0,1],by decide⟩),(NativeGoldArithmetic.neg 1,⟨[2],by decide⟩)],by decide⟩⟩
private theorem plainAdmitted : NativeGoldPackedShape.Admitted plain := by
  norm_num [NativeGoldPackedShape.Admitted,plain,NativeGoldPackedShape.roundDegree,NativeGoldPackedShape.maxArity,NativeFields.goldilocksModulus]
private theorem admitted : NativeGoldPackedShape.Admitted (NativeGoldKeySwitchExtraction.shape changed) := plainAdmitted
example : ¬PackedZeroFirst.Vanishes
    (NativeGoldPackedExpressionMeaning.arity (NativeGoldKeySwitchExtraction.shape changed))
    (NativeGoldPackedExpressionMeaning.coefficient (NativeGoldKeySwitchExtraction.shape changed))
    (NativeGoldPackedExpressionMeaning.factorIndex (NativeGoldKeySwitchExtraction.shape changed) admitted)
    (NativeGoldTailSource.roundTables 4 2
      (original changed changedWork (NativeGoldExtractionObligations.source changed changedWork ((List.range 32).map NativePrimeRequest.goldWord)))) :=
  false_relation changed changedWork admitted rfl _ (by unfold NativeGoldExtractionObligations.Nonvanishing; decide +kernel)
end NativeGoldExtractionRecoveryCases
