module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.job

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.data

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.InitialFalse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.InitialFalse

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.witness

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.helper_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.helper_receipt

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.work_128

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
  let caller ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.mk
  liftTermElabM do
    forallTelescope caller.type fun arguments _ => do
      let mut names : List Name := []
      for argument in arguments do
        let declaration ← argument.fvarId!.getDecl
        names := declaration.userName :: names
        let counts := constantCounts declaration.type
        for forbidden in [``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job,
            ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job,
            ``FormalProof4FHE.HasteBoots.AllocatedFamilyFunctions.Allocation,
            ``FormalProof4FHE.HasteBoots.AllocatedLookupTables.Geometry,
            ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.AllocatedLookupReadStability.Framing,
            ``FormalProof4FHE.HasteBoots.NativeScalarTranscriptExtension.RoundDomain,
            ``FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad,
            ``FormalProof4FHE.HasteBoots.CanonicalAllocatedIdentity.Healing,
            ``FormalProof4FHE.HasteBoots.SingleOpeningLifetimeSoundness.Failure,
            ``FormalProof4FHE.HasteBoots.OpeningLifetimeFamily.Failure] do
          unless counts.getD forbidden 0 = 0 do
            throwError "constructed native caller stores an analysis certificate"
      for required in [`chooseHelper, `chooseBatch, `memory, `lookup, `progress, `after, `executed, `original,
          `observed, `framed, `parentDomain, `registryFits, `proofDomain] do
        unless names.contains required do
          throwError "constructed native caller lost {required}"
  for theoremName in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.bound,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.work_128] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          names := (← argument.fvarId!.getDecl).userName :: names
        let expected := [`Memory, `bundle, `stage, `roots, `template, `code, `publicData, `privateData, `dummy, `coins]
        unless names.length = expected.length && expected.all names.contains do
          throwError "constructed native work bound assumes an extra caller, role, target, bound or event inclusion"
        let counts := constantCounts conclusion
        for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Failure,
            ``FormalProof4FHE.HasteBoots.PrivateCoinByteWork.expectedWork] do
          unless counts.getD required 0 = 1 do
            throwError "constructed native work bound changed its event or specified-work model"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.origin,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.origin]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.job,
        [``FormalProof4FHE.HasteBoots.LookupExecutionJob.recover]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.data,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob.data]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.InitialFalse,
        [``FormalProof4FHE.HasteBoots.ScalarChainHealing.value,
         ``FormalProof4FHE.HasteBoots.CanonicalAllocatedIdentity.truth]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.witness,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.read_framing,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.scalar_decoded,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.statement_fits,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.round_domain]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.helper_receipt,
        [``FormalProof4FHE.HasteBoots.OpeningReceiptProofSource.helper_execution,
         ``FormalProof4FHE.HasteBoots.LookupHelperClaimMeaning.checked_receipt]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.covered,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.witness]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.bound,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.helper_receipt,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.covered,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_admitted,
         ``FormalProof4FHE.HasteBoots.SeedOrderIdentityWork.bound]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.work_128,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.bound,
         ``FormalProof4FHE.HasteBoots.SeedOrderIdentityWork.rate_le_128])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "native work dependency is not inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "constructed native identity work must derive and use {dependency} exactly once"
  let .defnInfo failure ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Failure
    | throwError "native identity failure must be defined from actual callers"
  let counts := constantCounts failure.value
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork.Caller.InitialFalse,
      ``FormalProof4FHE.HasteBoots.InterpreterScalarLifetime.privateProgram] do
    unless counts.getD required 0 > 0 do
      throwError "native identity failure lost its original executed caller or initial falsity"
  for forbidden in [``FormalProof4FHE.HasteBoots.SeedOrderIdentityWork.Witness,
      ``FormalProof4FHE.HasteBoots.SeedOrderIdentityWork.Failure,
      ``FormalProof4FHE.HasteBoots.CanonicalIdentityWork.Failure] do
    unless counts.getD forbidden 0 = 0 do
      throwError "native identity failure must be defined before adaptive analysis witnesses"
