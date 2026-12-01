module
import all FormalProof4FHE.HasteBoots.PackedLinearFirstZero
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedLinearFirstZero.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedLinearFirstZero.select

/-- info: 'FormalProof4FHE.HasteBoots.PackedLinearFirstZero.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedLinearFirstZero.selected

/-- info: 'FormalProof4FHE.HasteBoots.PackedLinearFirstZero.Stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedLinearFirstZero.Stop

/-- info: 'FormalProof4FHE.HasteBoots.PackedLinearFirstZero.Stop.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedLinearFirstZero.Stop.mk

/-- info: 'FormalProof4FHE.HasteBoots.PackedLinearFirstZero.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedLinearFirstZero.stopped

/-- info: 'FormalProof4FHE.HasteBoots.PackedLinearFirstZero.index_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedLinearFirstZero.index_lt

/-- info: 'FormalProof4FHE.HasteBoots.PackedLinearFirstZero.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedLinearFirstZero.current

/-- info: 'FormalProof4FHE.HasteBoots.PackedLinearFirstZero.table_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedLinearFirstZero.table_heq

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
  requires ``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.select
    [``FormalProof4FHE.HasteBoots.PackedLinear.residual]
  requires ``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.selected
    [``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.select, ``FormalProof4FHE.HasteBoots.PackedLinear.Holds]
  requires ``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.stopped
    [``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.selected, ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.stopped]
  requires ``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.index_lt
    [``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.arity]
  requires ``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.current
    [``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.current]
  requires ``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.table_heq
    [``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.table_heq]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.Stop.mk
  let counts := constants declaration.type
  for dependency in [``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.select,
      ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At, ``FormalProof4FHE.HasteBoots.MatrixFold.foldFirst] do
    unless counts.getD dependency 0 > 0 do
      throwError "stopping constructor must retain the source-selected relation, actual cut and zero fold"
  liftTermElabM do
    forallTelescope declaration.type fun arguments _ => do
      unless arguments.size == 19 do
        throwError "stopping constructor must retain its eight parameters and eleven fields"
  let selector := constants (← body ``FormalProof4FHE.HasteBoots.PackedLinearFirstZero.select)
  for forbidden in [``FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim.Query.fold,
      `FormalProof4FHE.HasteBoots.NativeGoldCoefficientsQuery.interpret, `FormalProof4FHE.HasteBoots.OracleProgram.run] do
    unless selector.getD forbidden 0 == 0 do
      throwError "false relation selection must depend only on the source family"
