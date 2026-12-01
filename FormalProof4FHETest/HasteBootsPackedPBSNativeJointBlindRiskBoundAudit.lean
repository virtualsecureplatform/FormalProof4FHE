module
import all FormalProof4FHE.HasteBoots.PackedPBSNativeJointBlindRiskBound
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativeJointBlindRiskBound.native_safe_risk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativeJointBlindRiskBound.native_safe_risk_bound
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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedPBSNativeJointBlindRiskBound.native_safe_risk_bound
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        for forbidden in [``prEvent, ``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk] do
          unless countConstant forbidden localDeclaration.type = 0 do
            throwError "full native blind rate assumes a component probability/event in {localDeclaration.userName}"
        for forbidden in [``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready,
            ``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt] do
          if localDeclaration.type.getAppFn.isConstOf forbidden then
            throwError "full native blind rate must derive {forbidden} from the actual setup"
      for forbidden in [`initialState, `auditedInitial, `compatibleInitial] do
        if names.contains forbidden then
          throwError "full native blind rate must initialize {forbidden} from the actual setup"
      for required in [`original, `setupParameters, `controlParameters, `controls, `restricted,
          `finalBase, `productBase, `reconstructionBase, `comparisonBase, `extractionBase, `output,
          `nttCalibrated, `linearCalibrated, `accCalibrated, `monoCalibrated, `zeroCalibrated] do
        unless names.contains required do
          throwError "full native blind rate lost its verifier/calibration parameter {required}"
      for (name, expected) in [(``prEvent, 1),
          (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction.witness, 1),
          (``FormalProof4FHE.HasteBoots.HonestControlKeySetup.withKeys, 1),
          (``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk, 1),
          (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, 1)] do
        let actual := countConstant name conclusion
        unless actual = expected do
          throwError "full native blind rate: expected {expected} occurrences of {name}, got {actual}"
