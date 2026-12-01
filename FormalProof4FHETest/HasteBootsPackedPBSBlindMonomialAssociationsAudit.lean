module
import all FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.coefficient_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.coefficient_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.accumulator_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.accumulator_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.evaluation_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.evaluation_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.product_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.product_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.coefficient_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.coefficient_associated

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.evaluation_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.evaluation_associated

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
      [(``FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.coefficient_associated,
        [``FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage.coefficientParameters, ``FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage.accumulatorParameters]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations.evaluation_associated,
        [``FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage.evaluationParameters, ``FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage.productParameters]) ] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut supported := false
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          if localDeclaration.userName = `supported then
            supported := true
            unless countConstant ``FormalProof4FHE.HasteBoots.PackedPBSMonomialProduct.witness localDeclaration.type = 1 do
              throwError "source association lost the actual supported prefix"
          if localDeclaration.type.getAppFn.isConstOf ``Eq && localDeclaration.userName != `length then
            throwError "source association assumes metadata equality in {localDeclaration.userName}"
          unless countConstant ``prEvent localDeclaration.type = 0 do
            throwError "source association assumes a component probability"
        unless supported do
          throwError "actual source association lost execution support"
        for reader in readers do
          unless countConstant reader conclusion = 1 do
            throwError "actual source association lost reader {reader}"
