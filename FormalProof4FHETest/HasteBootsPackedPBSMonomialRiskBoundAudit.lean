module
import all FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskBound
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskBound.native_safe_risk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskBound.native_safe_risk_bound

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskBound.native_safe_risk_bound
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        unless countConstant ``prEvent localDeclaration.type = 0 do
          throwError "native risk rate must derive component probabilities, found {localDeclaration.userName}"
      for (name, expected) in [(``prEvent, 1),
          (``FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport.Risk, 1),
          (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, 1)] do
        let actual := countConstant name conclusion
        unless actual = expected do
          throwError "native risk bound: expected {expected} occurrences of {name}, got {actual}"
