module
import all FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.public_accumulator_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.public_accumulator_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.ntt_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.ntt_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.hadamard_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.hadamard_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.evaluation_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.evaluation_associated

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.reconstruction_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.reconstruction_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.second_reconstruction_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.second_reconstruction_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.transported_family_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.transported_family_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.ambient_family_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.ambient_family_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.accumulator_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.accumulator_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.monomial_ntt_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.monomial_ntt_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.monomial_product_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.monomial_product_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.monomial_evaluations_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.monomial_evaluations_associated

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.control_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.control_parameters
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
  for (theoremName, readers) in
      [(``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.evaluation_associated,
        [(``FormalProof4FHE.HasteBoots.TransportedOriginalNTTSource.parameters, 1),
         (``FormalProof4FHE.HasteBoots.TransportedOriginalHadamardSource.parameters, 1)]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.transported_family_parameters,
        [(``FormalProof4FHE.HasteBoots.ExecutedTransportedRectangularRadix.family, 1)]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.ambient_family_parameters,
        [(``FormalProof4FHE.HasteBoots.ExecutedAmbientRectangularRadix.family, 1)]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.accumulator_parameters,
        [(``FormalProof4FHE.HasteBoots.ExecutedAccumulatorInputs.parameters, 1)]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.control_parameters,
        [(``FormalProof4FHE.HasteBoots.PackedPBSHonestControlKeys.parameters, 1)]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters.monomial_evaluations_associated,
        [(``FormalProof4FHE.HasteBoots.AmbientSourceDescriptor.parameters, 2)])] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          if localDeclaration.type.getAppFn.isConstOf ``Eq then
            throwError "constructed PBS metadata assumes an equality in {localDeclaration.userName}"
          unless countConstant ``prEvent localDeclaration.type = 0 do
            throwError "constructed PBS metadata assumes a component probability"
        for (name, expected) in readers do
          unless countConstant name conclusion = expected do
            throwError "constructed PBS metadata lost its actual reader {name}"
