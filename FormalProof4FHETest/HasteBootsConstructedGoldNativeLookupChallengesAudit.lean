module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.framing

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.CompressionMiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.CompressionMiss

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.ReciprocalMiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.ReciprocalMiss

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.source_recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.source_recovered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.compression_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.compression_covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.reciprocal_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.reciprocal_covered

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
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.compression_covered,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.reciprocal_covered] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          let declaration ← argument.fvarId!.getDecl
          names := declaration.userName :: names
          let counts := constantCounts declaration.type
          for forbidden in [``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First,
              ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job,
              ``FormalProof4FHE.HasteBoots.AllocatedFamilyFunctions.Allocation,
              ``FormalProof4FHE.HasteBoots.AllocatedLookupTables.Geometry,
              ``FormalProof4FHE.HasteBoots.AllocatedLookupReadStability.Framing,
              ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad,
              ``FormalProof4FHE.HasteBoots.NativeSharedLookupConfig.Valid,
              ``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.Recovery,
              ``FormalProof4FHE.HasteBoots.LookupOffsetKernel.Event,
              `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs,
              `FormalProof4FHE.HasteBoots.HeapReadExecution.Execution] do
            unless counts.getD forbidden 0 = 0 do
              throwError "constructed challenge coverage assumes a geometry, read, calibration or kernel certificate"
        for required in [`caller, `policy, `requests, `rebuilt, `index, `dummy, `miss] do
          unless names.contains required do
            throwError "constructed challenge coverage lost original caller data {required}"
        for forbidden in [`framing, `safe, `first, `draw, `y, `r, `bounded, `small, `counts] do
          if names.contains forbidden then
            throwError "constructed challenge coverage must derive {forbidden}"
        let counts := constantCounts conclusion
        unless counts.getD ``FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad 0 = 1 do
          throwError "constructed challenge coverage must retain the seed-order exception"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.framing,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.read_framing]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.CompressionMiss,
        [``FormalProof4FHE.HasteBoots.LookupTupleTest.compression,
         ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.sources]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.ReciprocalMiss,
        [``FormalProof4FHE.HasteBoots.LookupReciprocalStatement.statement,
         ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.sources]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.source_recovered,
        [``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover_first,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.framing]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.compression_covered,
        [``FormalProof4FHE.HasteBoots.LookupProducedEndpoints.draws,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.source_recovered,
         ``FormalProof4FHE.HasteBoots.FirstCompressionCandidate.budget_of_payload,
         ``FormalProof4FHE.HasteBoots.LookupRequestRebuild.valid,
         ``FormalProof4FHE.HasteBoots.LookupTupleTest.test_full,
         ``FormalProof4FHE.HasteBoots.LookupScalarKernel.decoded_value,
         ``FormalProof4FHE.HasteBoots.LookupCompressionKernel.of_test]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.reciprocal_covered,
        [``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.endpoints,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.source_recovered,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.offsetCandidate,
         ``FormalProof4FHE.HasteBoots.LookupReciprocalStatement.test_full,
         ``FormalProof4FHE.HasteBoots.LookupRequestRebuild.valid,
         ``FormalProof4FHE.HasteBoots.NativeTupleLookupConfig.logical_lt_characteristic,
         ``FormalProof4FHE.HasteBoots.OffsetClassKernel.of_candidate])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "constructed challenge declaration has no inspectable body"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "constructed challenge coverage must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
