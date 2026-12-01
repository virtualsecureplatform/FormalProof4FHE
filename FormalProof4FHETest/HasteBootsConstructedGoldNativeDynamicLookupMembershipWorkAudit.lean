module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.Failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.include_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.include_fixed

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.work_128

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
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.bound,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.work_128] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          names := (← argument.fvarId!.getDecl).userName :: names
        let expected := [`Memory, `bundle, `stage, `profile, `code, `publicData, `privateData, `dummy, `coins]
        unless names.length = expected.length && expected.all names.contains do
          throwError "dynamic native work assumes fixed roots/template, an anchor, calibration, cutoff or event inclusion"
        let counts := constantCounts conclusion
        for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.Failure,
            ``FormalProof4FHE.HasteBoots.PrivateCoinByteWork.expectedWork] do
          unless counts.getD required 0 = 1 do
            throwError "dynamic native work changed its original nonmembership event or specified counter"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.covered,
        [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.covered,1),
         (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_profile,2),
         (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_parameters,1),
         (``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.pcs,1),
         (``FormalProof4FHE.HasteBoots.LookupPcsFamilyInclusion.include_family,1)]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.bound,
        [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.helper_receipt,1),
         (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.covered,1),
         (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helperOrigin,1),
         (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_admitted,1),
         (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_admitted,1),
         (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_profiles,1),
         (``FormalProof4FHE.HasteBoots.PrivateCoinSeedOrderProbability.lifetime_le_159,1),
         (``FormalProof4FHE.HasteBoots.CanonicalAllLookupJointWorkBound.bound,1),
         (``MeasureTheory.measure_union_le,1)]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.work_128,
        [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.bound,1),
         (``FormalProof4FHE.HasteBoots.LookupMembershipWork.rate_le_128,1)])] do
    let .thmInfo info ← getConstInfo name | throwError "dynamic native membership work must be a theorem"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork info.value
    for (dependency, expected) in required do
      unless counts.getD dependency 0 = expected do
        throwError "dynamic native work must use {dependency} {expected} time(s), found {counts.getD dependency 0}"
    for forbidden in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.bound,
        ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.work_128,
        `MeasureTheory.measure_iUnion_le] do
      unless counts.getD forbidden 0 = 0 do
        throwError "dynamic native work must not add separate fixed-context probability bounds"
  let .defnInfo failure ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.Failure
    | throwError "dynamic native failure must be defined from actual varying callers"
  let counts := constantCounts failure.value
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.View,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.RebuiltCaller,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Nonmember,
      ``FormalProof4FHE.HasteBoots.InterpreterScalarLifetime.privateProgram] do
    unless counts.getD required 0 > 0 do
      throwError "dynamic native failure lost its varying original view, caller or original tuple nonmembership"
  for forbidden in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.Failure,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.FalsePair,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic.EqualityMiss,
      ``FormalProof4FHE.HasteBoots.PrivateCoinAllLookupChallengeProbability.Event,
      ``FormalProof4FHE.HasteBoots.OpeningLifetimeFamily.Failure,
      ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
      `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs] do
    unless counts.getD forbidden 0 = 0 do
      throwError "dynamic native failure stores an analysis/call calibration or priced event as an input"
