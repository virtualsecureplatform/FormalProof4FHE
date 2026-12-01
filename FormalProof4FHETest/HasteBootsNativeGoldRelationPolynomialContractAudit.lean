module
import all FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.terminal

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.reduced_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.reduced_terminal

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.public_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.public_factor

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.native_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.native_metadata

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.message_guards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.message_guards

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.sent_degrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.sent_degrees

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.degrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.degrees

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.terminal
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.algebra_contract,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminalMeaning.accepted_check]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.reduced_terminal
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.algebra_contract,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminalMeaning.accepted_reduced]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.public_factor
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationVerification.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.initialized]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.native_metadata
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationVerification.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.begin_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.message_guards
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.native_metadata,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_checked,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.guards]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.sent_degrees
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.message_guards,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial_degree,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validated_degree]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.degrees
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.native_metadata,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.metadata_schema,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.first_degree,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.tail_degree]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.terminal, ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.reduced_terminal, ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.public_factor, ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.native_metadata, ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.message_guards, ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.sent_degrees, ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.degrees] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.expression,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized endpoint assumes an independent metadata, expression, polynomial, progress, tail-guard, authentication or security certificate"
