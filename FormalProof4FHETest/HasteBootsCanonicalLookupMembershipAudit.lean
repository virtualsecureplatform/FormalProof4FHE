module
import all FormalProof4FHE.HasteBoots.CanonicalLookupMembership
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.tuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.tuples

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.table

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.counts

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.counts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.counts_eq

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Passes

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Nonmember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Nonmember

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.CompressionMiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.CompressionMiss

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.ReciprocalMiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.ReciprocalMiss

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.rectangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.rectangular

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonpassing_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonpassing_covered

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.reciprocal_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.reciprocal_miss

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonmember_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonmember_covered

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

/-- Include Lean's generated proof fields when inspecting the public constructor. -/
private def proofFieldCounts (scope : Name) (expression : Expr) : CommandElabM (Std.HashMap Name Nat) := do
  let mut counts := constantCounts expression
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some name := pending.head? | break
    pending := pending.tail!
    if scope.isPrefixOf name && name.toString.contains "._proof_" && !visited.contains name then
      visited := name :: visited
      let declaration ← getConstInfo name
      let value ← match declaration with
        | .thmInfo info => pure info.value
        | .defnInfo info => pure info.value
        | _ => throwError "generated proof field has no inspectable body"
      let added := constantCounts value
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  return counts

run_cmd do
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonmember_covered
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.FalsePair,
            ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.EqualityMiss,
            ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.CompressionMiss,
            ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.ReciprocalMiss,
            `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs,
            `FormalProof4FHE.HasteBoots.HeapReadExecution.Execution,
            `FormalProof4FHE.HasteBoots.CallerFramedAllocatedJob.Job] do
          unless counts.getD forbidden 0 = 0 do
            throwError "canonical nonmembership assumes a derived obstruction or independent heap realization"
      for required in [`data, `valid, `dummy, `bad] do
        unless names.contains required do
          throwError "canonical nonmembership lost original job/request provenance {required}"
      for forbidden in [`values, `atValues, `counts, `rectangular, `domain, `total, `y, `r] do
        if names.contains forbidden then
          throwError "canonical nonmembership must recover {forbidden} from actual native preparation"
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.FalsePair,
          ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.EqualityMiss,
          ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.CompressionMiss,
          ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.ReciprocalMiss] do
        unless counts.getD required 0 = 1 do
          throwError "canonical nonmembership must retain all four native failure branches"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.tuples,
        [``FormalProof4FHE.HasteBoots.LookupTupleTest.tuples,
         ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.sources]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.table,
        [``FormalProof4FHE.HasteBoots.LookupTupleTest.publicRows]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonpassing_covered,
        [``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.rectangular,
         ``FormalProof4FHE.HasteBoots.RebuiltJobPublicGeometry.counts_vector,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.counts_eq,
         ``FormalProof4FHE.HasteBoots.LookupValidatedPublicTable.produced_total,
         ``FormalProof4FHE.HasteBoots.LookupValidatedPublicTable.produced_domain,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.nonpassing_covered]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.reciprocal_miss,
        [``FormalProof4FHE.HasteBoots.LookupValidatedPublicTable.produced_domain,
         ``FormalProof4FHE.HasteBoots.ReciprocalPolynomial.helper_identity_implies_root]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonmember_covered,
        [``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonpassing_covered,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.reciprocal_miss])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "canonical membership declaration is not inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.CanonicalLookupMembership value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "canonical membership must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
  let .defnInfo nonmember ← getConstInfo ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Nonmember
    | throwError "native nonmembership must be defined from original tuples and public rows"
  let counts := constantCounts nonmember.value
  for required in [``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.tuples,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.table] do
    unless counts.getD required 0 = 1 do
      throwError "canonical nonmembership changed its original tuple or public-table semantics"
