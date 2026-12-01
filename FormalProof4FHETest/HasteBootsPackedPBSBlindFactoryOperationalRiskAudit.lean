module
import all FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryOperationalRisk
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryOperationalRisk.risk_of_safe_public_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryOperationalRisk.risk_of_safe_public_claim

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryOperationalRisk.risk_of_safe_public_claim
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
            throwError "factory public reduction assumes its source association or failure event in {localDeclaration.userName}"
        if localDeclaration.type.getAppFn.isConstOf ``Eq then
          unless [`length, `coefficients, `rounds, `dimensions, `radix_eq, `initial_eq, `controlRoots,
              `productPassed, `count, `controls_eq, `rotations_eq, `publicInitial_eq].contains localDeclaration.userName do
            throwError "factory public reduction has an unexpected equality premise {localDeclaration.userName}"
        for forbidden in [``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt,
            ``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready] do
          if localDeclaration.type.getAppFn.isConstOf forbidden then
            throwError "factory public reduction must recover actual setup invariants"
        if localDeclaration.userName = `supported then
          unless countConstant ``FormalProof4FHE.HasteBoots.PackedPBSMonomialProduct.witness localDeclaration.type = 1 do
            throwError "factory reduction lost its literal native execution"
        if localDeclaration.userName = `setupSupported then
          unless countConstant ``FormalProof4FHE.HasteBoots.HonestJointKeySetup.witness localDeclaration.type = 1 do
            throwError "factory reduction lost both actual honest setups"
      for required in [`supported, `setupSupported, `initial_eq, `controlRoots, `keyEnough, `keyMargin,
          `restricted, `productPassed, `incorrect, `clear] do
        unless names.contains required do
          throwError "factory reduction lost required actual-run argument {required}"
      unless countConstant ``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk conclusion = 1 do
        throwError "factory reduction must conclude the exact bounded native arithmetic event"
      unless countConstant ``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad conclusion = 0 do
        throwError "safe factory reduction introduced another authentication exception"
      for required in [``FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.fixed_sources,
          ``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.nttBase,
          ``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.linearBase,
          ``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.accumulatorFactory,
          ``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.productBase,
          ``FormalProof4FHE.HasteBoots.RadixComparisonParameters.configure] do
        unless countConstant required conclusion > 0 do
          throwError "factory public reduction lost trusted native constructor {required}"
