module
import all FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.source_of_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.source_of_role

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.queries_of_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.queries_of_role

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.source_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.source_geometry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.resolve_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.resolve_original

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.with_control_keys' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.with_control_keys

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.coefficient_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.coefficient_resolves

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.hadamard_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.hadamard_resolves

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.input_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.input_resolves

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.accumulator_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.accumulator_resolves

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.control_key_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.control_key_admission

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.evaluation_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.evaluation_associated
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
  for (theoremName, expectedInputs) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.source_geometry, 2),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.control_key_admission, 1)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments _ => do
        unless arguments.size = expectedInputs do
          throwError "retained Gold dimensions/admissions must follow only from the actual bundle and radius"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.resolve_original
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      unless arguments.size = 3 do
        throwError "original reference resolution must derive constructor/domain/capacity certificates"
      for (name, expected) in
          [(``FormalProof4FHE.HasteBoots.ConstructedGoldSourceBorrowing.resolve, 1),
           (``FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters.source, 1),
           (``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.configured, 1)] do
        unless countConstant name conclusion = expected do
          throwError "original reference resolution lost its actual allocation or descriptor {name}"
