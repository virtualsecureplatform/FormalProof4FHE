module
import all FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk.output_from_joint_setup_or_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk.output_from_joint_setup_or_risk

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk.risk_of_safe_public_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk.risk_of_safe_public_claim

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
  for (theoremName, finalExceptions, nativeRuns) in
      [(``FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk.output_from_joint_setup_or_risk, 1, 1),
       (``FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk.risk_of_safe_public_claim, 0, 0)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          for forbidden in [``prEvent,
              ``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk] do
            unless countConstant forbidden localDeclaration.type = 0 do
              throwError "public operational coverage assumes its failure event in {localDeclaration.userName}"
          for forbidden in [``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt,
              ``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready] do
            if localDeclaration.type.getAppFn.isConstOf forbidden then
              throwError "public operational coverage must derive {forbidden} from the actual setup"
        for required in [`setupSupported, `initial_eq, `controlRoots, `supported] do
          unless names.contains required do
            throwError "public operational coverage lost its actual setup/prefix association {required}"
        for (name, expected) in [(``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk, 1),
            (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, finalExceptions),
            (``FormalProof4FHE.HasteBoots.NativeBlindRotation.run, nativeRuns)] do
          let actual := countConstant name conclusion
          unless actual = expected do
            throwError "public operational conclusion: expected {expected} occurrences of {name}, got {actual}"
        if finalExceptions = 0 then
          for required in [`controls_eq, `rotations_eq, `publicInitial_eq, `incorrect, `clear] do
            unless names.contains required do
              throwError "safe original public claim lost its constructor/event association {required}"
