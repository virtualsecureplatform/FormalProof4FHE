module
import all FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.small

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.rate

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.killed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.killed

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.conditional

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.actual

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.input_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.input_congr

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.small
    [``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.rate
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.killed
    [``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.values, ``FormalProof4FHE.HasteBoots.NativePackedInterpolation.nodes, ``FormalProof4FHE.HasteBoots.MatrixFold.foldFirst]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.conditional
    [``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.eventual_le_uniform, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.fresh, ``FormalProof4FHE.HasteBoots.MatrixCompression.first_zero_bound]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.actual
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.values, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderMeaning.pair_value, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderMeaning.words_value, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearFirstZero.native_entry]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.input_congr
    [``FormalProof4FHE.HasteBoots.EqualityCollectorInputCongruence.coefficients]
