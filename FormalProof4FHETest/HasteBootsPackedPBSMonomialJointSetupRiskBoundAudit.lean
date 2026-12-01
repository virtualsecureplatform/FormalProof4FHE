module
import all FormalProof4FHE.HasteBoots.PackedPBSMonomialJointSetupRiskBound
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSMonomialJointSetupRiskBound.native_safe_risk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSMonomialJointSetupRiskBound.native_safe_risk_bound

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedPBSMonomialJointSetupRiskBound.native_safe_risk_bound
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        unless countConstant ``prEvent localDeclaration.type = 0 do
          throwError "joint native risk rate must derive component probabilities, found {localDeclaration.userName}"
        for forbidden in [``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready,
            ``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt] do
          if localDeclaration.type.getAppFn.isConstOf forbidden then
            throwError "joint native risk rate must derive {forbidden} from the actual setup"
      for forbidden in [`initialState, `auditedInitial, `compatibleInitial] do
        if names.contains forbidden then
          throwError "joint native risk rate must initialize {forbidden} from the actual setup"
      for required in [`original, `setupParameters, `controlParameters, `controls, `restricted] do
        unless names.contains required do
          throwError "joint native risk rate lost its actual setup parameter {required}"
      for (name, expected) in [(``prEvent, 1),
          (``FormalProof4FHE.HasteBoots.HonestJointKeySetup.witness, 1),
          (``FormalProof4FHE.HasteBoots.HonestControlKeySetup.withKeys, 2),
          (``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk, 1),
          (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, 1)] do
        let actual := countConstant name conclusion
        unless actual = expected do
          throwError "joint native risk bound: expected {expected} occurrences of {name}, got {actual}"
