module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.RebuiltCaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.RebuiltCaller

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.Failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.work_128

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
  let caller ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.RebuiltCaller.mk
  liftTermElabM do
    forallTelescope caller.type fun arguments _ => do
      let mut names : List Name := []
      for argument in arguments do
        let declaration ← argument.fvarId!.getDecl
        names := declaration.userName :: names
        let counts := constantCounts declaration.type
        for forbidden in [``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job,
            ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job,
            ``FormalProof4FHE.HasteBoots.AllocatedLookupTables.Geometry,
            ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First,
            ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.NativeSharedLookupConfig.Valid,
            ``FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad,
            ``FormalProof4FHE.HasteBoots.LookupOffsetKernel.Event,
            `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs] do
          unless counts.getD forbidden 0 = 0 do
            throwError "constructed rebuilt caller stores a derived geometry, heap, read or analysis fact"
      for required in [`toCaller, `policy, `requests, `rebuilt] do
        unless names.contains required do
          throwError "constructed rebuilt caller lost original provenance {required}"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.bound,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.work_128] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          names := (← argument.fvarId!.getDecl).userName :: names
        let expected := [`Memory, `bundle, `stage, `roots, `template, `code, `publicData, `privateData, `dummy, `coins]
        unless names.length = expected.length && expected.all names.contains do
          throwError "constructed challenge work assumes an extra target, calibration, cutoff or inclusion premise"
        let counts := constantCounts conclusion
        for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.Failure,
            ``FormalProof4FHE.HasteBoots.PrivateCoinByteWork.expectedWork] do
          unless counts.getD required 0 = 1 do
            throwError "constructed challenge work changed its actual caller event or specified counter"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.covered,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.compression_covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.reciprocal_covered]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.bound,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.helper_receipt,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_admitted,
         ``FormalProof4FHE.HasteBoots.AllocatedOpeningLifetimeBound.helperOrigin,
         ``FormalProof4FHE.HasteBoots.PrivateCoinSeedOrderProbability.lifetime_le_159,
         ``FormalProof4FHE.HasteBoots.CanonicalAllLookupJointWorkBound.bound]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.work_128,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.bound,
         ``FormalProof4FHE.HasteBoots.LookupMembershipWork.rate_le_128])] do
    let .thmInfo info ← getConstInfo name | throwError "constructed challenge work must be a theorem"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork info.value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "constructed challenge work must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
  let .defnInfo failure ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.Failure
    | throwError "constructed challenge failure must be defined from actual callers"
  let counts := constantCounts failure.value
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.RebuiltCaller,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.CompressionMiss,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.ReciprocalMiss,
      ``FormalProof4FHE.HasteBoots.InterpreterScalarLifetime.privateProgram] do
    unless counts.getD required 0 > 0 do
      throwError "constructed challenge failure lost an original branch or actual enclosing execution"
  for forbidden in [``FormalProof4FHE.HasteBoots.PrivateCoinAllLookupChallengeProbability.Event,
      ``FormalProof4FHE.HasteBoots.FirstCompressionLifetime.Event,
      ``FormalProof4FHE.HasteBoots.OffsetLifetimeWork.Event,
      ``FormalProof4FHE.HasteBoots.LookupOffsetKernel.Event,
      ``FormalProof4FHE.HasteBoots.LookupMembershipWork.Failure] do
    unless counts.getD forbidden 0 = 0 do
      throwError "constructed challenge failure assumes its priced event as an input"
