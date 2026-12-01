module
import all FormalProof4FHE.HasteBoots.RectangularSourceGeometry
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.RectangularSourceGeometry.capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RectangularSourceGeometry.capacity

/-- info: 'FormalProof4FHE.HasteBoots.RectangularSourceGeometry.source_symbols' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RectangularSourceGeometry.source_symbols

/-- info: 'FormalProof4FHE.HasteBoots.RectangularSourceGeometry.square_parameters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RectangularSourceGeometry.square_parameters

/-- info: 'FormalProof4FHE.HasteBoots.RectangularSourceGeometry.source_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RectangularSourceGeometry.source_tag

/-- info: 'FormalProof4FHE.HasteBoots.RectangularSourceGeometry.helper_symbols' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RectangularSourceGeometry.helper_symbols

/-- info: 'FormalProof4FHE.HasteBoots.RectangularSourceGeometry.transported_routing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RectangularSourceGeometry.transported_routing

/-- info: 'FormalProof4FHE.HasteBoots.RectangularSourceGeometry.ambient_routing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RectangularSourceGeometry.ambient_routing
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
  for (theoremName, family) in
      [(``FormalProof4FHE.HasteBoots.RectangularSourceGeometry.transported_routing,
        ``FormalProof4FHE.HasteBoots.ExecutedTransportedRectangularRadix.family),
       (``FormalProof4FHE.HasteBoots.RectangularSourceGeometry.ambient_routing,
        ``FormalProof4FHE.HasteBoots.ExecutedAmbientRectangularRadix.family)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut rectangularHelper := false
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          if localDeclaration.type.getAppFn.isConstOf ``Eq then
            throwError "constructed lookup routing must derive metadata equality"
          if localDeclaration.userName = `h then
            rectangularHelper := localDeclaration.type.getAppFn.isConstOf
              ``FormalProof4FHE.HasteBoots.RecordedRectangularSource.Parameters
        unless rectangularHelper do
          throwError "constructed lookup routing lost its rectangular helper descriptor"
        for name in [family, ``FormalProof4FHE.HasteBoots.RectangularLookupSourceInterpretation.squareParameters] do
          unless countConstant name conclusion = 1 do
            throwError "constructed lookup routing lost its actual decoder reader {name}"
