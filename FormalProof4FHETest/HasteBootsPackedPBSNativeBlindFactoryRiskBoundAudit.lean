module
import all FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.native_safe_risk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.native_safe_risk_bound

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.safe_claim_to_risk_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.safe_claim_to_risk_probability_le

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.safe_claim_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.safe_claim_probability_le

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.charged_output_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.charged_output_probability_le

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
  for (theoremName, probabilities, risks, exceptions, claims, outputs, tails, charges, budgets) in
      [(``FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.native_safe_risk_bound, 1, 1, 1, 0, 0, 0, 0, 2),
       (``FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.safe_claim_to_risk_probability_le, 2, 1, 2, 1, 0, 0, 0, 0),
       (``FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.safe_claim_probability_le, 1, 0, 1, 1, 0, 0, 0, 2),
       (``FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound.charged_output_probability_le, 2, 0, 1, 0, 1, 1, 1, 2)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let conclusionConstants := constantCounts conclusion
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let argumentConstants := constantCounts localDeclaration.type
          for forbidden in [``prEvent, ``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk,
              ``FormalProof4FHE.HasteBoots.TransportedOriginalNTTSource.parameters,
              ``FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs.firstFamily,
              ``FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs.secondFamily] do
            unless argumentConstants.getD forbidden 0 = 0 do
              throwError "native numerical reduction assumes a failure probability or source association in {localDeclaration.userName}"
          for forbidden in [``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt,
              ``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready,
              ``FormalProof4FHE.HasteBoots.CheckpointExecution.Audited] do
            if localDeclaration.type.getAppFn.isConstOf forbidden then
              throwError "native numerical reduction must derive its setup and history invariants"
        for forbidden in [`setupSupported, `controlRoots, `initial_eq, `nttEncoding, `linearEncoding,
            `hadamardGeometry, `firstRouting, `secondRouting, `keyEnough, `keyMargin] do
          if names.contains forbidden then
            throwError "native numerical reduction must derive {forbidden} from its constructors and code admission"
        for required in [`source, `firstHelper, `secondHelper, `firstFits, `secondFits, `restricted,
            `publicKey, `publicInput, `count, `setupParameters, `rawConfig, `rawSecondConfig] do
          unless names.contains required do
            throwError "native numerical reduction lost actual construction argument {required}"
        for (name, expected) in [(``prEvent, probabilities),
            (``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk, risks),
            (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, exceptions),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput.wrongClaim, claims),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput.wrong, outputs),
            (``FormalProof4FHE.HasteBoots.RetainedCanonicalOutput.Wrong, tails),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionHistoryProgram.charge, charges),
            (``FormalProof4FHE.HasteBoots.RequestLookupPairMiddle.errorBudget, budgets)] do
          let actual := conclusionConstants.getD name 0
          unless actual = expected do
            throwError "native numerical conclusion: expected {expected} occurrences of {name}, got {actual}"
        unless conclusionConstants.getD ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction.witness 0 ≥ probabilities do
          throwError "native numerical events lost their actual complete verifier"
        for required in [``FormalProof4FHE.HasteBoots.AuthenticatedZeroCheck.nativeScheme,
            ``FormalProof4FHE.HasteBoots.RadixComparisonParameters.configure] do
          unless conclusionConstants.getD required 0 > 0 do
            throwError "native numerical reduction lost actual constructor {required}"
        unless conclusionConstants.getD ``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.accumulatorFactory 0 > 0 ||
            (conclusionConstants.getD ``FormalProof4FHE.HasteBoots.PublicAccumulatorLog.factory 0 > 0 &&
             conclusionConstants.getD ``FormalProof4FHE.HasteBoots.AmbientSourceGeometry.accumulator 0 > 0) do
          throwError "native numerical reduction lost the actual public-bound retained-source accumulator"
