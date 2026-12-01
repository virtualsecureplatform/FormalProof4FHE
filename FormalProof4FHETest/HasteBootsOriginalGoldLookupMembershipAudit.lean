module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership
import all FormalProof4FHETest.HasteBootsLookupInitialArithmeticSmoke
import all FormalProof4FHETest.HasteBootsReciprocalKernelSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.tuples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.tuples

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.table

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts_eq

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Passes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Passes

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.CompressionMiss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.CompressionMiss

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.ReciprocalMiss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.ReciprocalMiss

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.rectangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.rectangular

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonpassing_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonpassing_covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.reciprocal_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.reciprocal_miss

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonmember_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonmember_covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Healing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Healing

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.false_pair_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.false_pair_covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.detected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.detected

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.tuples
    [``FormalProof4FHE.HasteBoots.LookupTupleTest.tuples, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, ``FormalProof4FHE.HasteBoots.LookupOriginalSlots.Slots.slot]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.table
    [``FormalProof4FHE.HasteBoots.LookupTupleTest.publicRows]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupProofData.Proof.values, ``FormalProof4FHE.HasteBoots.NativeSharedLookupStatement.Tagged.ordinal, ``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldValue]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts_eq
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Passes
    [``FormalProof4FHE.HasteBoots.TupleLookupPair.Passes, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.tuples, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.table, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.tuples, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.table]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.CompressionMiss
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember, ``FormalProof4FHE.HasteBoots.TupleHash.hash, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.tuples, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.table]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.ReciprocalMiss
    [``FormalProof4FHE.HasteBoots.LookupReciprocalStatement.statement, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, ``FormalProof4FHE.HasteBoots.NativeSharedLookupStatement.Tagged.ordinal]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.rectangular
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.models_list, ``FormalProof4FHE.HasteBoots.NativeTupleLookupConfig.Spec.rectangular]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonpassing_covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.rectangular, ``FormalProof4FHE.HasteBoots.RebuiltJobPublicGeometry.counts_vector, ``FormalProof4FHE.HasteBoots.LookupValidatedPublicTable.produced_total, ``FormalProof4FHE.HasteBoots.LookupValidatedPublicTable.produced_domain, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.nonpassing_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.counts_eq]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.reciprocal_miss
    [``FormalProof4FHE.HasteBoots.LookupValidatedPublicTable.produced_domain, ``FormalProof4FHE.HasteBoots.ReciprocalPolynomial.helper_identity_implies_root]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonmember_covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonpassing_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.reciprocal_miss]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Healing
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sumPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.partialPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.fullPolynomial, ``FormalProof4FHE.HasteBoots.NativeGoldInterpolationPolynomial.polynomial, ``FormalProof4FHE.HasteBoots.LookupScalarGrammar.identityInfo, ``FormalProof4FHE.HasteBoots.LookupScalarGrammar.sumInfo]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.false_pair_covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.identityTruth, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.Consequences]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.detected
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonmember_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.false_pair_covered]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.nonmember_covered,
      ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.detected] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constants localDeclaration.type
          for forbidden in [`FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.FalsePair,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.EqualityMiss,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Healing,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.Covered,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.CompressionMiss,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.ReciprocalMiss,
              `FormalProof4FHE.HasteBoots.LookupIdentityCausalReduction.Wrong, `Polynomial, `MvPolynomial] do
            unless counts.getD forbidden 0 = 0 do
              throwError "nonmembership must derive native detection alternatives"
          for forbidden in [`sources, `helpers, `table, `counts, `point, `polynomial, `rNonzero, `publicTotal, `notPasses] do
            if localDeclaration.userName == forbidden then
              throwError "nonmembership must recover {forbidden}"

namespace FormalProof4FHE.HasteBoots.OriginalMembershipMissCases
open scoped BigOperators
open NativeExtensionFields (Goldilocks3)
noncomputable section

-- A truthful helper total and zero weighted residual can coexist with a
-- nonzero Boolean residual. The semantic split must retain the equality miss.
example : (∑ cell, HasteBootsLookupInitialArithmeticSmoke.helpers cell) = 2 ∧
    (∃ cell, HasteBootsLookupInitialArithmeticSmoke.errors cell ≠ 0) ∧
    (∑ cell, PackedEqualityCube.weight (fun _ : Fin 1 => (1/2 : Goldilocks3)) cell *
      HasteBootsLookupInitialArithmeticSmoke.errors cell) = 0 :=
  ⟨HasteBootsLookupInitialArithmeticSmoke.truthful_total,HasteBootsLookupInitialArithmeticSmoke.nonzero_residual,
    HasteBootsLookupInitialArithmeticSmoke.midpoint_misses⟩

-- Repeated missing source values can survive at an allowed offset, so a
-- reciprocal root is separate from a false initial equation or public pole.
example : LookupReciprocalKernel.test (fun _ : Fin 2 => (0 : Goldilocks3))
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (-2) ∧
    LookupPairChallengeBounds.Domain (fun _ : Fin 1 => (1 : Goldilocks3)) (-2) :=
  HasteBootsReciprocalKernelSmoke.repeated_source_root
end
end FormalProof4FHE.HasteBoots.OriginalMembershipMissCases
