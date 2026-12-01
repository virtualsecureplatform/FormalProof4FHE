module
import all FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.ProgramResult' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.ProgramResult

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.witness

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.program

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.erase

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.finalState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.finalState

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.accepted

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.wrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.wrong

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.flag

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.execute

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.accepted_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.accepted_erase

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.project_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.project_witness

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.observe_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.observe_witness

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.wrong_probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.wrong_probability_eq

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.output_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.output_probability_le

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

private partial def hasConcreteSimulation (expression : Expr) : Bool :=
  if expression.isApp && expression.getAppFn.isConstOf ``simulateQ then
    let mapped := expression.appArg!
    if mapped.isApp && mapped.getAppFn.isConstOf ``Functor.map &&
        mapped.appArg!.getAppFn.isConstOf ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.program then
      true
    else descend expression
  else descend expression
where
  descend (expression : Expr) : Bool :=
    match expression with
    | .app fn arg => hasConcreteSimulation fn || hasConcreteSimulation arg
    | .lam _ type body _ | .forallE _ type body _ => hasConcreteSimulation type || hasConcreteSimulation body
    | .letE _ type value body _ => hasConcreteSimulation type || hasConcreteSimulation value || hasConcreteSimulation body
    | .mdata _ body | .proj _ _ body => hasConcreteSimulation body
    | _ => false

run_cmd do
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.execute
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``prEvent,
            ``FormalProof4FHE.HasteBoots.CheckpointRecordScope.Scoped,
            ``FormalProof4FHE.HasteBoots.CheckpointExecution.State] do
          unless counts.getD forbidden 0 = 0 do
            throwError "operational execution assumes an analysis state or security certificate"
      for forbidden in [`dummy, `restricted, `initial, `compatible, `sourceAssociation] do
        if names.contains forbidden then
          throwError "operational execution must erase ghost input {forbidden}"
      for required in [`publicKey, `publicInput, `output, `base, `hs, `linearBase,
          `finalBase, `productBase, `reconstructionBase, `extractionBase,
          `setupParameters, `controlParameters, `controls] do
        unless names.contains required do
          throwError "operational execution lost actual verifier argument {required}"
      let expected ← Term.elabTerm (← `(ProbComp Bool)) none
      unless ← isDefEq conclusion expected do
        throwError "operational execution must return the literal computed acceptance bit"
    let some value := declaration.value? | throwError "operational execution has no executable definition"
    let counts := constantCounts value
    for (required, expected) in [(``FormalProof4FHE.HasteBoots.CheckpointExecution.canonical, 1),
        (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.program, 2),
        (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.flag, 1)] do
      unless counts.getD required 0 = expected do
        throwError "operational execution: expected {expected} occurrences of {required}, got {counts.getD required 0}"
    unless hasConcreteSimulation value do
      throwError "operational execution must simulate the actual complete program and computed flag"
    unless counts.getD ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction.witness 0 = 0 do
      throwError "operational execution must not call the ghost witness"
  for (theoremName, observations, probabilities) in
      [(``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.observe_witness, 1, 0),
       (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.wrong_probability_eq, 1, 2)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constantCounts localDeclaration.type
          unless counts.getD ``prEvent 0 = 0 do
            throwError "operational projection must prove its event identity without assuming a bound"
        let counts := constantCounts conclusion
        unless counts.getD ``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicExecution.execute 0 = observations &&
            counts.getD ``prEvent 0 = probabilities do
          throwError "operational projection lost the exact complete experiment or event identity"
