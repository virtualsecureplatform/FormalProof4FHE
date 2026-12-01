module
import all FormalProof4FHE.HasteBoots.CanonicalLookupEquality
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupEquality.Recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupEquality.Recovery

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupEquality.candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupEquality.candidate

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupEquality.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupEquality.recover

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupEquality.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupEquality.first

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupEquality.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupEquality.test

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupEquality.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupEquality.covered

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.covered
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First,
            ``FormalProof4FHE.HasteBoots.EqualityFactorCandidate.Candidate,
            ``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.Recovery,
            ``FormalProof4FHE.HasteBoots.NativeGoldLookupEquality.DrawEvidence,
            `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs,
            `FormalProof4FHE.HasteBoots.HeapReadExecution.Execution,
            `FormalProof4FHE.HasteBoots.CallerFramedAllocatedJob.Job] do
          unless counts.getD forbidden 0 = 0 do
            throwError "canonical EQ coverage assumes an independent read, draw, factor or heap realization"
      for required in [`data, `rootsFit, `framing, `parentDomain, `before, `bytes, `valid, `dummy, `safe, `missed] do
        unless names.contains required do
          throwError "canonical EQ coverage lost original caller provenance {required}"
      unless (constantCounts conclusion).getD ``FormalProof4FHE.HasteBoots.EqualityLifetime.Event 0 = 1 do
        throwError "canonical EQ misses must reach the original adaptive lifetime event"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.recover,
        [``FormalProof4FHE.HasteBoots.AllocatedEqualityParentFamily.with_roots,
         ``FormalProof4FHE.HasteBoots.AllocatedLookupReadStability.allocated_ancestry]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.first,
        [``FormalProof4FHE.HasteBoots.NativeSharedLookupPrelude.protocol_contract,
         ``FormalProof4FHE.HasteBoots.EqualityCollectorLogs.request,
         ``FormalProof4FHE.HasteBoots.EqualityCollectorLogs.source_first,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.native]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.test,
        [``FormalProof4FHE.HasteBoots.EqualityCandidateResidual.scalar_full,
         ``FormalProof4FHE.HasteBoots.CallerEqualityResidual.test_cast,
         ``FormalProof4FHE.HasteBoots.CallerEqualityResidual.point_heq]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.covered,
        [``FormalProof4FHE.HasteBoots.CallerEqualityResidual.positive,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.first,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.recover,
         ``FormalProof4FHE.HasteBoots.EqualityFactorCandidate.attach,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.test,
         ``FormalProof4FHE.HasteBoots.EqualityCandidateKernel.of_test])] do
    let .thmInfo info ← getConstInfo name | throwError "canonical EQ recovery must be a theorem"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.CanonicalLookupEquality info.value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "canonical EQ recovery must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
