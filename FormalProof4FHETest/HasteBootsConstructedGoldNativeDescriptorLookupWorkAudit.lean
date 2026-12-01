module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.Failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.failure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.failure_iff

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.work_128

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
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.bound,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.work_128] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          names := (← argument.fvarId!.getDecl).userName :: names
        let expected := [`Memory, `bundle, `profile, `code, `publicData, `privateData, `dummy, `coins]
        unless names.length = expected.length && expected.all names.contains do
          throwError "descriptor-level native work assumes a source identity, semantic flag, security bound or inclusion premise"
        let counts := constantCounts conclusion
        for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.Failure,
            ``FormalProof4FHE.HasteBoots.PrivateCoinByteWork.expectedWork] do
          unless counts.getD required 0 = 1 do
            throwError "descriptor-level work changed its actual event or specified counter"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.covered,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.nonmember_iff]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.failure_iff,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.nonmember_iff]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.bound,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.bound]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.work_128,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.work_128])] do
    let .thmInfo info ← getConstInfo name | throwError "descriptor-level native work must be a theorem"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork info.value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "descriptor-level native work must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
  let .defnInfo failure ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork.Failure
    | throwError "descriptor lookup failure must be defined from actual callers and physical words"
  let counts := constantCounts failure.value
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.Nonmember,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork.RebuiltCaller,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.View,
      ``FormalProof4FHE.HasteBoots.InterpreterScalarLifetime.privateProgram] do
    unless counts.getD required 0 > 0 do
      throwError "descriptor lookup failure lost actual native execution or its physical-source interpretation"
  for forbidden in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Failure,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Nonmember,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
      ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.sources_eq,
      ``FormalProof4FHE.HasteBoots.PrivateCoinAllLookupChallengeProbability.Event] do
    unless counts.getD forbidden 0 = 0 do
      throwError "descriptor lookup failure assumes its analysis table identity or priced event"
