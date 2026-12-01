module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.HelperFailure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.HelperFailure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.helper_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.helper_failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.helper_truth_or_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.helper_truth_or_failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.all_helpers_truth_or_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.all_helpers_truth_or_failure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.round_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.round_domain

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.statement_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.statement_fits

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.scalar_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.scalar_decoded

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.false_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.false_identity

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
  for theoremName in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.helper_truth_or_failure,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.all_helpers_truth_or_failure,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.false_identity] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent, ``IsPrimitiveRoot, ``Code.minDist,
              ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job,
              ``FormalProof4FHE.HasteBoots.AllocatedFamilyFunctions.Allocation,
              ``FormalProof4FHE.HasteBoots.AllocatedLookupTables.Geometry,
              ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              ``FormalProof4FHE.HasteBoots.NativeScalarTranscriptExtension.RoundDomain,
              ``FormalProof4FHE.HasteBoots.SingleOpeningLifetimeSoundness.Failure,
              ``FormalProof4FHE.HasteBoots.OpeningLifetimeFamily.Failure,
              ``FormalProof4FHE.HasteBoots.CanonicalAllocatedIdentity.Healing] do
            unless counts.getD forbidden 0 = 0 do
              throwError "constructed identity assumes geometry, calibration, scalar or opening failure certificates"
        for forbidden in [`geometry, `allocation, `admitted, `helperAdmitted, `sourceAdmitted,
            `frames, `decoded, `statementFits, `domain, `sourceFraming, `helperFraming] do
          if names.contains forbidden then
            throwError "constructed identity must derive {forbidden} from execution and the original domains"
        for required in [`bundle, `stage, `roots, `template, `executed, `original, `program, `observed] do
          unless names.contains required do
            throwError "constructed identity lost {required}"
  for (theoremName, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.helper_failure,
        [``FormalProof4FHE.HasteBoots.LookupHelperClaimMeaning.checked_receipt,
         ``FormalProof4FHE.HasteBoots.CanonicalAllocatedHelperCoverage.helper,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.helper_truth_or_failure,
        [``FormalProof4FHE.HasteBoots.ExtensionQuery.coefficients_false_claim,
         ``FormalProof4FHE.HasteBoots.LookupTerminalDecoding.helper_decodes]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.false_identity,
        [``FormalProof4FHE.HasteBoots.CanonicalAllocatedIdentity.false_identity,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.round_domain,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.statement_fits,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.scalar_decoded,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_admitted])] do
    let declaration ← getConstInfo theoremName
    let .thmInfo theoremInfo := declaration | throwError "constructed identity coverage must be a theorem"
    let counts := constantCounts theoremInfo.value
    for name in required do
      unless counts.getD name 0 = 1 do
        throwError "constructed identity must derive and use {name}"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity.false_identity
  liftTermElabM do
    forallTelescope declaration.type fun _ conclusion => do
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Receipt,
          ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helperTarget,
          ``FormalProof4FHE.HasteBoots.CanonicalAllocatedIdentity.Healing,
          ``FormalProof4FHE.HasteBoots.SingleOpeningLifetimeSoundness.SourceBad,
          ``FormalProof4FHE.HasteBoots.OpeningLifetimeFamily.Failure] do
        unless counts.getD required 0 > 0 do
          throwError "identity reduction must retain the original receipt, actual healing and joint opening events"
