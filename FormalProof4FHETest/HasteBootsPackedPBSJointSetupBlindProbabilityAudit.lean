module
import all FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.comparison_earlier_safe_event_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.comparison_earlier_safe_event_le

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.increment_earlier_safe_event_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.increment_earlier_safe_event_le

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.earlier_safe_event_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.earlier_safe_event_le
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
  for (theoremName, predicateInputs, completeWitness, setupDraws) in
      [(``FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.comparison_earlier_safe_event_le,
        1, ``FormalProof4FHE.HasteBoots.PackedPBSKeySwitchComparisons.witness, 0),
       (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.increment_earlier_safe_event_le,
        2, ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupIncrement.witness, 1),
       (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability.earlier_safe_event_le,
        2, ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction.witness, 1)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut foundEvent := false
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          unless countConstant ``prEvent localDeclaration.type = 0 do
            throwError "blind-event contraction must derive continuation probabilities, found {localDeclaration.userName}"
          if localDeclaration.userName = `event then
            foundEvent := true
            forallTelescopeReducing localDeclaration.type fun inputs _ => do
              unless inputs.size = predicateInputs do
                throwError "blind-event contraction lost its setup/prefix arguments"
        unless foundEvent do
          throwError "blind-event contraction lost its earlier predicate"
        for (name, expected) in [(``prEvent, 2),
            (completeWitness, 1),
            (``FormalProof4FHE.HasteBoots.HonestJointKeySetup.witness, setupDraws),
            (``FormalProof4FHE.HasteBoots.PackedPBSMonomialProduct.witness, 1),
            (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, 2)] do
          let actual := countConstant name conclusion
          unless actual = expected do
            throwError "blind-event contraction: expected {expected} occurrences of {name}, got {actual}"
