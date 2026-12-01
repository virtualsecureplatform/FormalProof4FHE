module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.allocation

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.parameter_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.parameter_geometry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.geometry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.sourceRole' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.sourceRole

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helperRole' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helperRole

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helperTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helperTarget

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_admitted

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_radius

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_radius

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
  for theoremName in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.parameter_geometry,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.geometry,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_admitted,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_admitted,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helper_radius,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_radius] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent, ``IsPrimitiveRoot, ``Code.minDist,
              ``FormalProof4FHE.HasteBoots.NativeGoldParameterStore.Reachable,
              ``FormalProof4FHE.HasteBoots.AllocatedFamilyFunctions.Allocation,
              ``FormalProof4FHE.HasteBoots.AllocatedLookupTables.Geometry,
              ``FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry,
              ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
            unless counts.getD forbidden 0 = 0 do
              throwError "constructed lookup must derive allocation, geometry and decoder calibrations"
  for (definitionName, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.allocation,
        [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.configured,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.assembled]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.helperTarget,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.context,
         ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.context])] do
    let declaration ← getConstInfo definitionName
    let some value := declaration.value? | throwError "constructed lookup definition has no body"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation value
    for name in required do
      unless counts.getD name 0 = 1 do
        throwError "constructed lookup {definitionName} must retain {name}; got {counts.getD name 0}"
