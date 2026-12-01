module
import all FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicBlindPrefix
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicBlindPrefix.wrong_claim_safe_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicBlindPrefix.wrong_claim_safe_reached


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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicBlindPrefix.wrong_claim_safe_reached
  liftTermElabM do
    forallTelescopeReducing declaration.type fun _ conclusion => do
      for (name, expected) in [(``FormalProof4FHE.HasteBoots.PackedPBSMonomialProduct.witness, 1),
          (``FormalProof4FHE.HasteBoots.HonestControlKeySetup.withKeys, 1),
          (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, 1),
          (``FormalProof4FHE.HasteBoots.NativeBlindRotation.run, 1)] do
        let actual := countConstant name conclusion
        unless actual = expected do
          throwError "safe public blind prefix: expected {expected} occurrences of {name}, got {actual}"
