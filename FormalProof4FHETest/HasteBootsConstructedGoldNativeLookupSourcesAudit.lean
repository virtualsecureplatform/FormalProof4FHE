module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.cube_logical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.cube_logical

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.source_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.source_width

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.logicalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.logicalAt

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sourceAt_eq_logical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sourceAt_eq_logical

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.logicalSources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.logicalSources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sources_eq_logical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sources_eq_logical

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
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.cube_logical,
        [``FormalProof4FHE.HasteBoots.GoldHistoryPublicExtraction.cube_congr,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_eq_logical]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.logicalAt,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sourceAt_eq_logical,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.cube_logical,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.source_radius,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.same_address]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sources_eq_logical,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sourceAt_eq_logical])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "constructed native source identity must be inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "native source identity must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sourceAt_eq_logical
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for argument in arguments do
        let counts := constantCounts (← argument.fvarId!.getDecl).type
        for forbidden in [``FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad,
            ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.logicalAt] do
          unless counts.getD forbidden 0 = 0 do
            throwError "native source equality must not assume hash safety, calibration or a logical-source equality certificate"
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.CanonicalAllocatedTables.sourceAt,
          ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.logicalAt] do
        unless counts.getD required 0 = 1 do
          throwError "native source equality lost the actual canonical source or constructed descriptor"
