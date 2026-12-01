module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helperClass' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helperClass

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_stage_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_stage_eq

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_role_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_role_eq

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_parameters

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.SourceIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.SourceIndex

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.sourceOrigin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.sourceOrigin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.sourceRole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.sourceRole

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source_admitted

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source_profiles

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
  let .defnInfo index ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.SourceIndex
    | throwError "the all-role source index must be defined"
  let counts := constantCounts index.value
  for required in [``Sigma, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.Stage,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.SourceIndex] do
    unless counts.getD required 0 > 0 do
      throwError "all-role source indexing must retain every original stage/view/slot"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helperClass,
        [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.roleIndex]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_role_eq,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_stage_eq]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_parameters,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.helper_stage_eq]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.sourceOrigin,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.sourceOrigin]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source_admitted,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_admitted]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles.source_profiles,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews.source_profiles])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "native role routing must be inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles value
    for dependency in required do
      -- `decide` retains roleIndex in its proposition and decision instance.
      let expected := if dependency == ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.roleIndex then 2 else 1
      unless counts.getD dependency 0 = expected do
        throwError "native role routing must derive and use {dependency} {expected} time(s), found {counts.getD dependency 0}"
