module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.View' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.View

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.allocation

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.SourceIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.SourceIndex

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.sourceOrigin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.sourceOrigin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_admitted

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_profiles

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_parameters

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_profile

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helperOrigin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helperOrigin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_admitted

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

/-- Include Lean's generated proof fields when inspecting the public constructor. -/
private def proofFieldCounts (scope : Name) (expression : Expr) : CommandElabM (Std.HashMap Name Nat) := do
  let mut counts := constantCounts expression
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some name := pending.head? | break
    pending := pending.tail!
    if scope.isPrefixOf name && name.toString.contains "._proof_" && !visited.contains name then
      visited := name :: visited
      let declaration ← getConstInfo name
      let value ← match declaration with
        | .thmInfo info => pure info.value
        | .defnInfo info => pure info.value
        | _ => throwError "generated proof field has no inspectable body"
      let added := constantCounts value
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  return counts

run_cmd do
  let view ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.View.mk
  liftTermElabM do
    forallTelescope view.type fun arguments _ => do
      let mut names : List Name := []
      for argument in arguments do
        names := (← argument.fvarId!.getDecl).userName :: names
      let expected := [`profile, `roots, `template, `profile_eq]
      unless names.length = expected.length && expected.all names.contains do
        throwError "dynamic native view must store only actual roots/template and their original profile equality"
  let .defnInfo index ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.SourceIndex
    | throwError "dynamic source index must retain the complete view and original slot"
  let counts := constantCounts index.value
  for required in [``Sigma, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.View,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.context, ``Fin] do
    unless counts.getD required 0 > 0 do
      throwError "dynamic source index lost a complete original view or registry slot"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.context,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.context]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.allocation,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.allocation]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source,
        [``FormalProof4FHE.HasteBoots.RegistryPublicSource.context]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.sourceOrigin,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.allocation,
         ``FormalProof4FHE.HasteBoots.RegistryPublicSource.origin]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_admitted,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_admitted]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helperOrigin,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.allocation,
         ``FormalProof4FHE.HasteBoots.AllocatedOpeningLifetimeBound.helperOrigin]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.helper_admitted,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "dynamic native view construction is not inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews value
    for dependency in required do
      -- Dependent origin fields repeat the allocation in generated proof types.
      let expected := if dependency == ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.allocation then
          if name == ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.sourceOrigin then 21 else 3
        else 1
      unless counts.getD dependency 0 = expected do
        throwError "dynamic native view must derive and use {dependency} {expected} time(s), found {counts.getD dependency 0}"
