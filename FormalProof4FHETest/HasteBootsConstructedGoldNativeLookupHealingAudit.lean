module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.read_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.read_framing

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.recover

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.false_identity_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.false_identity_covered

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

run_cmd do
  for theoremName in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.read_framing,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.recover,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.false_identity_covered] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job,
              ``FormalProof4FHE.HasteBoots.AllocatedFamilyFunctions.Allocation,
              ``FormalProof4FHE.HasteBoots.AllocatedLookupTables.Geometry,
              ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.AllocatedLookupReadStability.Framing,
              ``FormalProof4FHE.HasteBoots.NativeScalarTranscriptExtension.RoundDomain,
              ``FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad] do
            unless counts.getD forbidden 0 = 0 do
              throwError "constructed healing assumes a recovery, calibration or seed-order certificate"
        for required in [`bundle, `stage, `roots, `template, `executed, `original, `program, `observed,
            `framed, `parentDomain, `registryFits, `proofDomain] do
          unless names.contains required do
            throwError "constructed healing lost the original caller input {required}"
        for forbidden in [`framing, `safe, `frames, `decoded, `statementFits, `domain] do
          if names.contains forbidden then
            throwError "constructed healing must derive {forbidden}"
  for (theoremName, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.read_framing,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob.data,
         ``FormalProof4FHE.HasteBoots.LookupFramingRecovery.job_framing]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.recover,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.read_framing,
         ``FormalProof4FHE.HasteBoots.CanonicalNativeHealingCoverage.recover,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.statement_fits,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.round_domain]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.false_identity_covered,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.false_identity,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.recover,
         ``FormalProof4FHE.HasteBoots.ProgramOpeningLifetime.root_bad])] do
    let .thmInfo info ← getConstInfo theoremName | throwError "healing coverage must be a theorem"
    let counts := constantCounts info.value
    for name in required do
      unless counts.getD name 0 = 1 do
        throwError "constructed healing must derive and use {name} exactly once"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing.false_identity_covered
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for argument in arguments do
        let counts := constantCounts (← argument.fvarId!.getDecl).type
        for forbidden in [``FormalProof4FHE.HasteBoots.CanonicalAllocatedIdentity.Healing,
            ``FormalProof4FHE.HasteBoots.SingleOpeningLifetimeSoundness.Failure,
            ``FormalProof4FHE.HasteBoots.OpeningLifetimeFamily.Failure] do
          unless counts.getD forbidden 0 = 0 do
            throwError "false native identity coverage assumes an analysis failure"
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Receipt,
          ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helperTarget,
          ``FormalProof4FHE.HasteBoots.CanonicalScalarLifetime.Event,
          ``FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad,
          ``FormalProof4FHE.HasteBoots.SingleOpeningLifetimeSoundness.SourceBad,
          ``FormalProof4FHE.HasteBoots.OpeningLifetimeFamily.Failure] do
        unless counts.getD required 0 > 0 do
          throwError "native identity coverage lost its original receipt or an adaptive failure alternative"
