module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial
import all FormalProof4FHETest.HasteBootsSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.Job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.Job

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.dimension

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.helper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.helper

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.source

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.residual

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.weighted

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.EqualityMiss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.EqualityMiss

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.sumTruth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.sumTruth

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identityTruth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identityTruth

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.sum_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.sum_truth

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identity_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identity_truth

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.claims

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.FalsePair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.FalsePair

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.false_pair_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.false_pair_iff

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.obstruction

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.nonpassing_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.nonpassing_covered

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.dimension
    [``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin.padding, ``FormalProof4FHE.HasteBoots.NativeSharedLookupBody.Bound.sourceVariables]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.helper
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperScalar]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.source
    [``FormalProof4FHE.HasteBoots.ExtensionLookupIdentity.hashTable, ``FormalProof4FHE.HasteBoots.LookupSourceFlattening.flatten, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, ``FormalProof4FHE.HasteBoots.LookupOriginalSlots.Slots.slot]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.residual
    [``FormalProof4FHE.HasteBoots.ReciprocalMask.residual, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.source, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.helper, ``FormalProof4FHE.HasteBoots.FlatMatrixFold.index]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.weighted
    [``FormalProof4FHE.HasteBoots.PackedEqualityCube.weight, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.residual, ``FormalProof4FHE.HasteBoots.LookupIdentityView.View.eqPoint]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.EqualityMiss
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.residual, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.weighted]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.sumTruth
    [``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.truth, ``FormalProof4FHE.HasteBoots.ScalarLookupExpression.sumArity, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.helper]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identityTruth
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.fullFactors, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.partialFactors, ``FormalProof4FHE.HasteBoots.NativeSharedLookupStatement.Prepared.tag, ``FormalProof4FHE.HasteBoots.NativeSharedLookupStatement.Tagged.request]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.sum_truth
    [``FormalProof4FHE.HasteBoots.ScalarLookupExpression.sum_initial]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identity_truth
    [``FormalProof4FHE.HasteBoots.ScalarLookupExpression.full_initial, ``FormalProof4FHE.HasteBoots.ScalarLookupExpression.partial_initial]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.claims
    [``FormalProof4FHE.HasteBoots.LookupScalarGrammar.protocol_pair]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.FalsePair
    [``FormalProof4FHE.HasteBoots.ScalarChainHealing.value, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.sumTruth, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identityTruth]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.false_pair_iff
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.claims, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.sum_truth, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identity_truth]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.obstruction
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.false_pair_iff]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.nonpassing_covered
    [``FormalProof4FHE.HasteBoots.LookupReciprocalEnforcement.not_passes_obstruction, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.obstruction]
  let fields := constants (← getConstInfo ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.Job.mk).type
  for required in [``FormalProof4FHE.HasteBoots.AllocatedLookupIdentity.NativeOrigin,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform,
      ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters,
      ``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job] do
    unless fields.getD required 0 > 0 do
      throwError "original semantic job must retain {required}"
  for forbidden in [`Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.MatrixFold.Cube,
      `FormalProof4FHE.HasteBoots.AllocatedFamilyFunctions.Allocation,
      `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry,
      `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log] do
    unless fields.getD forbidden 0 = 0 do
      throwError "original semantic job must derive tables, geometry and polynomial data"

namespace FormalProof4FHE.HasteBoots.OriginalInitialClaimCases
open HasteBootsSmoke.SharedLookupStatementSmoke

-- A zero-job request's count row is not used for the next prepared job.
-- Repeated request zero jobs retain count row zero; the final job uses row two.
example : (NativeSharedLookupStatement.initialClaims (counts.set 1 [word 99]) preparedJobs).map (List.map rawWord) =
    (NativeSharedLookupStatement.initialClaims counts preparedJobs).map (List.map rawWord) := by decide +kernel

noncomputable section
example (bundle : ClassicalGoldRoleBundle.Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (body : NativeSharedLookupBody.Bound)
    (data : OriginalGoldLookupInitial.Job bundle .coefficients .helper (Or.inl rfl) ctx world body)
    (short : OriginalGoldLookupInitial.dimension data = 20) : False := by
  have rows := OriginalGoldLookupFactors.helper_rows bundle .helper ctx data.origin data.sameHelper data.index data.job
  change (ClassicalGoldRoleBundle.parameters bundle .helper).numVariables.val = OriginalGoldLookupInitial.dimension data at rows
  have actual := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).1
  change (ClassicalGoldRoleBundle.parameters bundle .helper).numVariables.val = 21 at actual
  omega
example (bundle : ClassicalGoldRoleBundle.Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (body : NativeSharedLookupBody.Bound)
    (data : OriginalGoldLookupInitial.Job bundle .finalCoefficients .finalHelper (Or.inr rfl) ctx world body)
    (short : OriginalGoldLookupInitial.dimension data = 10) : False := by
  have rows := OriginalGoldLookupFactors.helper_rows bundle .finalHelper ctx data.origin data.sameHelper data.index data.job
  change (ClassicalGoldRoleBundle.parameters bundle .finalHelper).numVariables.val = OriginalGoldLookupInitial.dimension data at rows
  have actual := (ClassicalGoldRoleBundle.stage_geometry bundle .finalHelper).1
  change (ClassicalGoldRoleBundle.parameters bundle .finalHelper).numVariables.val = 11 at actual
  omega
end
end FormalProof4FHE.HasteBoots.OriginalInitialClaimCases
