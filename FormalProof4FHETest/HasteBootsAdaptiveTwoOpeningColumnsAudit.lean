module
import all FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.experiment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.experiment

/-- info: 'FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.distance

/-- info: 'FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.product_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.product_bound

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
  requires ``FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.experiment
    [``uniformSample, ``FormalProof4FHE.HasteBoots.ColumnOpening.Agrees]
  requires ``FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.distance
    [``Code.minDist_le_dist, ``hammingDist_triangle]
  requires ``FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.product_bound
    [``FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.distance, ``FormalProof4FHE.HasteBoots.ColumnOpening.probability_le, ``FormalProof4FHE.HasteBoots.ColumnOpening.probability_eq, ``prEvent_bind_le_of_forall_le, ``prEvent_bind_le_prEvent_mul_of_forall_le]
