module
import all FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber.family

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber.original_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber.original_tables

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber.family
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearMatchedSlots.binding, ``FormalProof4FHE.HasteBoots.NativeGoldLinearMatchedSlots.source_on_fiber, ``FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion.old_packet]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber.original_tables
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber.family, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts.tables_eq_source]
