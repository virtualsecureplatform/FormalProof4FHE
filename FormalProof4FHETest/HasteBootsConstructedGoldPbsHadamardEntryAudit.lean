module
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.config' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.config

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.setup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.setup

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.original_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.original_input

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.Equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.Equation

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equation

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equality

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.program
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.retained,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.setup]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.original_input
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.original_input,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.shape]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equality
    [``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationEqualityContract.data]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equation
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.original_input,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized_equation]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equation,``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equality] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized PBS prefix assumes an independent polynomial, geometry, draw, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native PBS prefix substitutes initialized batch execution"

namespace ConstructedGoldPbsHadamardEntryCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldPbsHadamardEntry
example : (NativeGoldPbsValidation.dimensions (config 1 1) 4).map
    (fun dimensions => List.ofFn (fun index => (dimensions index).val)) = some [19,21,9,11] := by decide +kernel
example : (NativeGoldPbsValidation.decomposition (config 1 1)).map
    (fun pair => (pair.1.val,pair.2.val)) = some (2097152,8) := by decide +kernel
example : (NativeGoldPbsValidation.decomposition (config 1 0)).isNone = true := by decide +kernel
example (bundle : ClassicalGoldRoleBundle.Bundle) :
    NativeGoldPbsParameters.retained bundle 5 = ClassicalGoldRoleBundle.parameters bundle .helper ∧
    NativeGoldPbsParameters.retained bundle 16 = ClassicalGoldRoleBundle.parameters bundle .finalHelper := ⟨rfl,rfl⟩
example (bundle : ClassicalGoldRoleBundle.Bundle) :
    NativeGoldPbsParameters.retained bundle 13 = (ClassicalGoldRoleBundle.entry bundle 2).initialized.parameters := rfl
end ConstructedGoldPbsHadamardEntryCases
