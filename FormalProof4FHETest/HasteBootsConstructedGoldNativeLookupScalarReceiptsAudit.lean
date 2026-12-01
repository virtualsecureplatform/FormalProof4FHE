module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.Recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.Recovered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.source_terminal_no_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.source_terminal_no_bad

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_terminals_or_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_terminals_or_bad

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.ScalarOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.ScalarOutcome

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.Verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.Verified

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.source_truth_or_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.source_truth_or_covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_truth_or_covered_or_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_truth_or_covered_or_bad

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_truth_or_covered_or_bad_of_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_truth_or_covered_or_bad_of_domain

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
  for theoremName in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_terminals_or_bad,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_truth_or_covered_or_bad_of_domain] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent, ``IsPrimitiveRoot, ``Code.minDist,
              ``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin,
              ``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job,
              ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal,
              ``FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation.Associated,
              ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.Recovered,
              ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.Verified,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchAnySourceRisk.Accepted,
              ``FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered] do
            unless counts.getD forbidden 0 = 0 do
              throwError "complete caller bridge assumes terminal, source, acceptance or per-receipt framing certificates"
        for required in [`bundle, `stage, `roots, `template, `executed, `original] do
          unless names.contains required do
            throwError "complete caller bridge lost {required}"
        for forbidden in [`job, `terminal, `origin, `associated, `noBad, `responseFits, `sourceSmall, `helperWidth] do
          if names.contains forbidden then
            throwError "complete caller bridge must derive {forbidden}"
        let counts := constantCounts conclusion
        unless counts.getD ``Or 0 = 1 &&
            counts.getD ``FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad 0 = 1 &&
            counts.getD ``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job 0 = 2 do
          throwError "all original jobs/columns must share exactly one complete-history hash bad event"
  for (theoremName, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.source_terminal_no_bad,
        [``FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.job_projection,
         ``FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation.associated_no_bad]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.source_truth_or_covered,
        [``FormalProof4FHE.HasteBoots.SourceOpeningObligationLifetime.preparation,
         ``FormalProof4FHE.HasteBoots.SourceOpeningLifetimeWitness.accepted,
         ``FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedChallenge.prepared_link,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_truth_or_covered]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.all_truth_or_covered_or_bad_of_domain,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_small,
         ``FormalProof4FHE.HasteBoots.CollectedBatchFramingRecovery.receipts_framed,
         ``FormalProof4FHE.HasteBoots.OpeningReceiptProofSource.source_response_fits])] do
    let declaration ← getConstInfo theoremName
    let .thmInfo theoremInfo := declaration | throwError "caller bridge must be a theorem"
    let counts := constantCounts theoremInfo.value
    for name in required do
      unless counts.getD name 0 = 1 do
        throwError "caller bridge must derive and use {name} from actual native execution"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts.Recovered
  let some value := declaration.value? | throwError "recovered receipt view has no body"
  let counts := constantCounts value
  unless counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal 0 = 2 &&
      counts.getD ``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.Receipt 0 > 0 do
    throwError "caller recovery must retain a real batch receipt and its actual raw terminal"
