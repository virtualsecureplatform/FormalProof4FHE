module
import all FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.dimension

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.helper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.helper

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.source

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.residual

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.weighted

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.EqualityMiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.EqualityMiss

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.sum_truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.sum_truth

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.identity_truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.identity_truth

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.claims

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.FalsePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.FalsePair

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.false_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.false_pair_iff

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.obstruction

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.nonpassing_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.nonpassing_covered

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
  for name in [``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.claims,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.obstruction,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.nonpassing_covered] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constantCounts (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.CallerFramedAllocatedJob.Job,
              `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs,
              `FormalProof4FHE.HasteBoots.HeapReadExecution.Execution] do
            unless counts.getD forbidden 0 = 0 do
              throwError "canonical native arithmetic assumes an independent heap or proof buffer"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.helper,
        [(``FormalProof4FHE.HasteBoots.CanonicalAllocatedTables.helpers,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.source,
        [(``FormalProof4FHE.HasteBoots.CanonicalAllocatedTables.sources,1),
         (``FormalProof4FHE.HasteBoots.ExtensionLookupIdentity.hashTable,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.sum_truth,
        [(``FormalProof4FHE.HasteBoots.ScalarLookupExpression.sum_initial,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.identity_truth,
        [(``FormalProof4FHE.HasteBoots.ScalarLookupExpression.full_initial,1),
         (``FormalProof4FHE.HasteBoots.ScalarLookupExpression.partial_initial,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.claims,
        [(``FormalProof4FHE.HasteBoots.LookupScalarGrammar.protocol_pair,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.FalsePair,
        [(``FormalProof4FHE.HasteBoots.ScalarChainHealing.value,2),
         (``FormalProof4FHE.HasteBoots.AllocatedSumAlternatives.truth,1),
         (``FormalProof4FHE.HasteBoots.CanonicalAllocatedIdentity.truth,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.false_pair_iff,
        [(``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.claims,1),
         (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.sum_truth,1),
         (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.identity_truth,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.obstruction,
        [(``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.false_pair_iff,2)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.nonpassing_covered,
        [(``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.obstruction,1),
         (``FormalProof4FHE.HasteBoots.LookupReciprocalEnforcement.not_passes_obstruction,1)])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "canonical native arithmetic declaration is not inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic value
    for (dependency, expected) in required do
      unless counts.getD dependency 0 = expected do
        throwError "canonical arithmetic must use {dependency} {expected} time(s), found {counts.getD dependency 0}"
  let obstruction ← getConstInfo ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.obstruction
  liftTermElabM do
    forallTelescope obstruction.type fun _ conclusion => do
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.FalsePair,
          ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.EqualityMiss] do
        unless counts.getD required 0 = 1 do
          throwError "native arithmetic must retain the originally false pair and actual equality-miss alternatives"
