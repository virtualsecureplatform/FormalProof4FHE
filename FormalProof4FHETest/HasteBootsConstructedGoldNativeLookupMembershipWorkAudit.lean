module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.Failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.work_128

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
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.bound,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.work_128] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          names := (← argument.fvarId!.getDecl).userName :: names
        let expected := [`Memory, `bundle, `stage, `roots, `template, `code, `publicData, `privateData, `dummy, `coins]
        unless names.length = expected.length && expected.all names.contains do
          throwError "constructed membership work assumes an extra target, security bound, cutoff or event inclusion"
        let counts := constantCounts conclusion
        for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.Failure,
            ``FormalProof4FHE.HasteBoots.PrivateCoinByteWork.expectedWork] do
          unless counts.getD required 0 = 1 do
            throwError "constructed membership work changed its original native event or specified counter"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.covered,
        [``FormalProof4FHE.HasteBoots.LookupRequestRebuild.valid,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.nonmember_covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.scalar_decoded,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.statement_fits,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.round_domain,
         ``FormalProof4FHE.HasteBoots.CanonicalPairedIdentityWork.covered,
         ``FormalProof4FHE.HasteBoots.CanonicalLookupEquality.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.compression_covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges.reciprocal_covered]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.bound,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.helper_receipt,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_admitted,
         ``FormalProof4FHE.HasteBoots.AllocatedOpeningLifetimeBound.helperOrigin,
         ``FormalProof4FHE.HasteBoots.PrivateCoinSeedOrderProbability.lifetime_le_159,
         ``FormalProof4FHE.HasteBoots.CanonicalAllLookupJointWorkBound.bound]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.work_128,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.bound,
         ``FormalProof4FHE.HasteBoots.LookupMembershipWork.rate_le_128])] do
    let .thmInfo info ← getConstInfo name | throwError "constructed membership work must be a theorem"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork info.value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "constructed membership work must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
  let .defnInfo failure ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.Failure
    | throwError "constructed membership failure must be defined from actual native callers"
  let counts := constantCounts failure.value
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.RebuiltCaller,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Nonmember,
      ``FormalProof4FHE.HasteBoots.InterpreterScalarLifetime.privateProgram] do
    unless counts.getD required 0 > 0 do
      throwError "constructed membership failure lost actual execution or original tuple nonmembership"
  for forbidden in [``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.FalsePair,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.EqualityMiss,
      ``FormalProof4FHE.HasteBoots.CanonicalPairedIdentityWork.Witness,
      ``FormalProof4FHE.HasteBoots.LookupMembershipWork.Failure,
      ``FormalProof4FHE.HasteBoots.PrivateCoinAllLookupChallengeProbability.Event,
      ``FormalProof4FHE.HasteBoots.OpeningLifetimeFamily.Failure,
      ``FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad,
      `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs] do
    unless counts.getD forbidden 0 = 0 do
      throwError "constructed native membership assumes its analysis obstruction or priced event as an input"
