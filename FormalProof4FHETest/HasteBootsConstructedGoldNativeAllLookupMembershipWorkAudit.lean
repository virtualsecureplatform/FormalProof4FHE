module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.include_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.include_stage

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Active

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.HelperIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.HelperIndex

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helperIndexFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helperIndexFintype

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_count

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Anchor

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.anchor_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.anchor_exists

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.anchor

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helperRole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helperRole

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helperOrigin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helperOrigin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_admitted

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_width

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.work_128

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
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.bound,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.work_128] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          names := (← argument.fvarId!.getDecl).userName :: names
        let expected := [`Memory, `bundle, `profile, `code, `publicData, `privateData, `dummy, `coins]
        unless names.length = expected.length && expected.all names.contains do
          throwError "all-role native membership must derive roles, helper anchors, sources, calibration and shared work charges"
        let counts := constantCounts conclusion
        for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Failure,
            ``FormalProof4FHE.HasteBoots.PrivateCoinByteWork.expectedWork] do
          unless counts.getD required 0 = 1 do
            throwError "all-role native membership changed its actual failure event or specified counter"
  let anchor ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Anchor.mk
  liftTermElabM do
    forallTelescope anchor.type fun arguments _ => do
      let mut names : List Name := []
      let mut original := false
      let mut receipt := false
      for argument in arguments do
        let declaration ← argument.fvarId!.getDecl
        names := declaration.userName :: names
        let counts := constantCounts declaration.type
        original := original || counts.getD ``FormalProof4FHE.HasteBoots.CanonicalLookupMembership.Nonmember 0 > 0
        receipt := receipt || counts.getD ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Receipt 0 > 0
        for forbidden in [``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.SingleOpeningLifetimeSoundness.Failure] do
          unless counts.getD forbidden 0 = 0 do
            throwError "actual helper anchors must not store calibration or PCS failure assumptions"
      for required in [`stage, `view, `receipt, `selected, `realized] do
        unless names.contains required do
          throwError "actual helper anchor lost original provenance {required}"
      unless original && receipt do
        throwError "every helper anchor must retain an actual original receipt and tuple nonmembership"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_count,
        [``Fintype.card_subtype_le]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.anchor_exists,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.helper_receipt]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.anchor,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.anchor_exists]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helperOrigin,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helperOrigin]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_admitted,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_admitted]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.covered,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_parameters,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_role_eq,
         ``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.pcs,
         ``FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.include_family]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.bound,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_count,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.helper_admitted,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source_admitted,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source_profiles,
         ``FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.bound]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.work_128,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.bound,
         ``FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.rate_le_128])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "all-role native work must be inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "all-role native work must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
    for forbidden in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.bound,
        ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.work_128,
        ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork.bound,
        `MeasureTheory.measure_iUnion_le] do
      unless counts.getD forbidden 0 = 0 do
        throwError "all-role composition must not sum separate stage/context probability bounds"
  let .defnInfo failure ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork.Failure
    | throwError "all-role failure must retain actual dynamic native callers"
  let counts := constantCounts failure.value
  unless counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork.Failure 0 = 1 do
    throwError "all-role failure must be original dynamic native tuple nonmembership"
