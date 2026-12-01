module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.single

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.blindContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.blindContext

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.Miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.Miss

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.canonical

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.covers

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.expectedCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.expectedCharge

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.safe_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.safe_bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.bound

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.single
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.blindContext
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.loopInput, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Call.context]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.Miss
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.program, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Miss, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.canonical
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.covers
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearSequence.initialized_models, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.canonical, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPairFiber.radix_ready, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.covers]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.expectedCharge
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.totalCharge, ``FormalProof4FHE.HasteBoots.ProgramReceiptCoverage.totalCharge, ``FormalProof4FHE.HasteBoots.ProgramReceiptCollision.totalCharge]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.safe_bound
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.covers, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.lifetime, ``FormalProof4FHE.HasteBoots.ProgramReceiptCoverage.bad_le, ``FormalProof4FHE.HasteBoots.ProgramReceiptCollision.bad_le]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.bound
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.safe_bound]
  let charges := constants (← body ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.expectedCharge)
  unless charges.getD ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.totalCharge 0 == 2 &&
      charges.getD ``FormalProof4FHE.HasteBoots.ProgramReceiptCoverage.totalCharge 0 == 1 &&
      charges.getD ``FormalProof4FHE.HasteBoots.ProgramReceiptCollision.totalCharge 0 == 1 do
    throwError "two source-stage ledgers must share exactly one receipt and one collision charge"
  let event := constants (← body ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.Miss)
  unless event.getD ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Miss 0 == 2 &&
      event.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.program 0 > 0 &&
      event.getD ``FormalProof4FHE.HasteBoots.NativeGoldLinearPairFiber.Ready 0 == 0 &&
      event.getD ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Witness 0 == 0 do
    throwError "initialized miss event must use the actual complete run without independent model certificates"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.canonical,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.covers,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.safe_bound,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.bound] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [``FormalProof4FHE.HasteBoots.NativeGoldLinearPairFiber.Ready,
              ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Witness,
              ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader,
              ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First,
              ``FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed,
              ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common,
              ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec,
              ``FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts.AtFirst] do
            unless counts.getD forbidden 0 == 0 do
              throwError "initialized probability bound assumes an independent source, reader, first cut, framing, layout or query certificate"
        if name == ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.bound then
          let counts := constants conclusion
          unless counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst.Bad 0 == 1 &&
              counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound.expectedCharge 0 == 1 do
            throwError "inherited exceptional event and shared charge must each occur once"
