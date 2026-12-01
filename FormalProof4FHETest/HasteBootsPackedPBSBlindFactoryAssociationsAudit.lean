module
import all FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_encoding

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_geometry

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_input_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_input_associated

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_digit_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_digit_associated

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_encoding

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_geometry

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_input_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_input_associated

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_digit_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_digit_associated

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.accumulator_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.accumulator_geometry

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.accumulator_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.accumulator_parameters

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.result_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.result_associated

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
      [(``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_parameters,
        [``FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs.firstFamily]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_parameters,
        [``FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs.secondFamily]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_input_associated,
        [``FormalProof4FHE.HasteBoots.ExecutedAccumulatorInputs.parameters, ``FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs.firstFamily]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_input_associated,
        [``FormalProof4FHE.HasteBoots.ExecutedAccumulatorInputs.parameters, ``FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs.secondFamily]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.first_digit_associated,
        [``FormalProof4FHE.HasteBoots.PackedPBSDifferenceDigitNTT.digitEntry, ``FormalProof4FHE.HasteBoots.TransportedOriginalNTTSource.parameters]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.second_digit_associated,
        [``FormalProof4FHE.HasteBoots.PackedPBSDifferenceDigitNTT.digitEntry, ``FormalProof4FHE.HasteBoots.TransportedOriginalNTTSource.parameters]),
       (``FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations.result_associated,
        [``FormalProof4FHE.HasteBoots.PackedPBSResultAccumulatorSource.resultEntry, ``FormalProof4FHE.HasteBoots.PackedPBSResultAccumulatorSource.externalParameters]) ] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut supported := false
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          if localDeclaration.userName = `supported then
            supported := true
            unless countConstant ``FormalProof4FHE.HasteBoots.PackedPBSAccumulator.witness localDeclaration.type = 1 do
              throwError "source association lost the actual supported prefix"
          if localDeclaration.type.getAppFn.isConstOf ``Eq && localDeclaration.userName != `length then
            throwError "source association assumes metadata equality in {localDeclaration.userName}"
          unless countConstant ``prEvent localDeclaration.type = 0 do
            throwError "source association assumes a component probability"
        unless supported do
          throwError "actual source association lost execution support"
        for reader in readers do
          unless countConstant reader conclusion > 0 do
            throwError "actual source association lost reader {reader}"
