module
import all FormalProof4FHE.HasteBoots.BlindSourceComparisonStage
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.fixed_source_tag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.fixed_source_tag

/-- info: 'FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.fixed_callbacks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.fixed_callbacks

/-- info: 'FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.source_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.source_parameters

/-- info: 'FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.heights

/-- info: 'FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.source_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.source_tag

/-- info: 'FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.fixed_scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.fixed_scheme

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
  let .defnInfo declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.BlindSourceComparisonStage.scheme
    | throwError "native blind comparison must remain a concrete constructor"
  for name in [``FormalProof4FHE.HasteBoots.RectangularPBSComparisonStage.scheme,
      ``FormalProof4FHE.HasteBoots.RadixComparisonParameters.configure,
      ``FormalProof4FHE.HasteBoots.RectangularSourceGeometry.domain] do
    unless countConstant name declaration.value > 0 do
      throwError "native blind comparison lost its actual constructor component {name}"
