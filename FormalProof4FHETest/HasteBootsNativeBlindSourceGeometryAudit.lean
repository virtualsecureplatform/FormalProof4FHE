module
import all FormalProof4FHE.HasteBoots.NativeBlindSourceGeometry
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeBlindSourceGeometry.zero_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeBlindSourceGeometry.zero_native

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.NativeBlindSourceGeometry.zero_native
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        if localDeclaration.type.getAppFn.isConstOf ``Eq then
          throwError "native interpolation/source commutation must not assume a constructor equality"
      for name in [``FormalProof4FHE.HasteBoots.AuthenticatedZeroCheck.nativeScheme,
          ``FormalProof4FHE.HasteBoots.AmbientSourceGeometry.zero] do
        unless countConstant name conclusion = 2 do
          throwError "commutation must preserve both actual verifier constructors"
