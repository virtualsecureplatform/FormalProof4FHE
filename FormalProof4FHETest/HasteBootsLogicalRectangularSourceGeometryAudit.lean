module
import all FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.capacity

/-- info: 'FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.source_symbols' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.source_symbols

/-- info: 'FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.source_parameters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.source_parameters

/-- info: 'FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.source_padding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.source_padding

/-- info: 'FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.helper_padding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.helper_padding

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.source_parameters
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        if localDeclaration.type.getAppFn.isConstOf ``Eq then
          throwError "logical source geometry must derive decoder identity"
      for required in [`source, `helper, `sourceFits, `helperFits] do
        unless names.contains required do
          throwError "logical lookup geometry lost physical descriptor or padding fit {required}"
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.RectangularLookupSourceInterpretation.squareParameters,
          ``FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.geometry] do
        unless counts.getD required 0 > 0 do
          throwError "logical lookup geometry lost its actual padded decoder"
