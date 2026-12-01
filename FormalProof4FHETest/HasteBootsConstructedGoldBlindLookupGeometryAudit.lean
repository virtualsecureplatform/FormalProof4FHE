module
import all FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.helper_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.helper_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.fits

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.capacity

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.source_symbols' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.source_symbols

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.source_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.source_parameters

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.padding_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.padding_zero

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.helper_widths' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.helper_widths

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.query_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.query_counts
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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.source_parameters
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        if localDeclaration.type.getAppFn.isConstOf ``Eq then
          throwError "native Gold lookup metadata must be constructor-derived"
      unless countConstant ``FormalProof4FHE.HasteBoots.RectangularLookupSourceInterpretation.squareParameters conclusion = 1 do
        throwError "native Gold lookup source lost its actual decoder reader"
      unless conclusion.getAppFn.isConstOf ``Eq do
        throwError "native Gold lookup source lost its metadata equality"
      let right := conclusion.getAppArgs[2]!
      unless right.getAppFn.isConstOf ``FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.source do
        throwError "native Gold lookup decoder must equal the retained original allocation"
  let widths ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.helper_widths
  liftTermElabM do
    forallTelescopeReducing widths.type fun _ conclusion => do
      for name in [``FormalProof4FHE.HasteBoots.PaddedMixedWidthLookupOpeningFamily.packedWidth,
          ``FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry.symbolWidth] do
        unless countConstant name conclusion = 1 do
          throwError "native Gold helper lost its separate test/code widths"
