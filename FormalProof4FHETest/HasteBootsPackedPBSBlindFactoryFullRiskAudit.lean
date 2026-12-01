module
import all FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.risk_of_safe_public_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.risk_of_safe_public_claim

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.safe_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.safe_probability_le

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.safe_output_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.safe_output_probability_le

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.charged_output_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.charged_output_probability_le

open Lean Elab Command Meta

private partial def countConstant (name : Name) (expression : Expr) : Nat :=
  (if expression.isConstOf name then 1 else 0) +
    match expression with
    | .app fn arg => countConstant name fn + countConstant name arg
    | .lam _ type body _ | .forallE _ type body _ => countConstant name type + countConstant name body
    | .letE _ type value body _ => countConstant name type + countConstant name value + countConstant name body
    | .mdata _ body | .proj _ _ body => countConstant name body
    | _ => 0

run_cmd do
  for (theoremName, probabilities, exceptions, claims, outputs, tails, charges) in
      [(``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.risk_of_safe_public_claim, 0, 0, 0, 0, 0, 0),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.safe_probability_le, 2, 2, 1, 0, 0, 0),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.safe_output_probability_le, 3, 3, 0, 1, 1, 0),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk.charged_output_probability_le, 3, 2, 0, 1, 1, 1)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          for forbidden in [``prEvent, ``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk,
              ``FormalProof4FHE.HasteBoots.TransportedOriginalNTTSource.parameters,
              ``FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs.firstFamily,
              ``FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs.secondFamily,
              ``FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage.coefficientParameters,
              ``FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage.evaluationParameters] do
            unless countConstant forbidden localDeclaration.type = 0 do
              throwError "full-return reduction assumes a component probability, risk or source association in {localDeclaration.userName}"
          for forbidden in [``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt,
              ``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready,
              ``FormalProof4FHE.HasteBoots.CheckpointExecution.Audited] do
            if localDeclaration.type.getAppFn.isConstOf forbidden then
              throwError "full-return reduction must derive setup invariants from the complete execution"
          if localDeclaration.userName = `supported then
            unless countConstant ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction.witness localDeclaration.type > 0 do
              throwError "full-return risk must use the literal complete verifier support"
        for forbidden in [`setupSupported, `controlRoots, `initial_eq, `evaluationAssociated, `firstRouting,
            `secondRouting, `firstInputAssociated, `resultAssociated, `monomialCoefficientAssociated] do
          if names.contains forbidden then
            throwError "full-return reduction must recover {forbidden} from its actual execution and constructors"
        for required in [`p, `keyEnough, `keyMargin, `restricted, `rotations_eq, `count,
            `setupParameters, `rawFirstConfig, `rawSecondConfig] do
          unless names.contains required do
            throwError "full-return reduction lost native construction argument {required}"
        if probabilities = 0 then
          for required in [`returned, `supported, `event, `clear] do
            unless names.contains required do
              throwError "pointwise full-return risk lost argument {required}"
        for (name, expected) in [(``prEvent, probabilities),
            (``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk, 1),
            (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, exceptions),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput.wrongClaim, claims),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput.wrong, outputs),
            (``FormalProof4FHE.HasteBoots.RetainedCanonicalOutput.Wrong, tails),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionHistoryProgram.charge, charges)] do
          let actual := countConstant name conclusion
          unless actual = expected do
            throwError "full-return conclusion: expected {expected} occurrences of {name}, got {actual}"
        unless countConstant ``FormalProof4FHE.HasteBoots.HonestControlKeySetup.withKeys conclusion > 0 do
          throwError "full-return arithmetic event lost the generated control roots"
        unless countConstant ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction.witness conclusion ≥ probabilities do
          throwError "full-return probability events must retain the same complete verifier"
