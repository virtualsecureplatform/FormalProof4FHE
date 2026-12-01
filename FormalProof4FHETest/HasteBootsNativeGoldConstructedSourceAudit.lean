module
import all FormalProof4FHE.HasteBoots.NativeGoldConstructedSource
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.runtime_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.runtime_preserved

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.geometry

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius_small

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube_eq_analysis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube_eq_analysis

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.batch_source_eq_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.batch_source_eq_public

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.native128_quota' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.native128_quota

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.context
    [``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.parameters]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.origin
    [``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.entry_good, ``FormalProof4FHE.HasteBoots.NativeGoldParameterInitialization.finish_origin, ``FormalProof4FHE.HasteBoots.NativeGoldEncodedParameters.retained_code]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.geometry
    [``FormalProof4FHE.HasteBoots.ConstructedGoldSourceDescriptor.physical_dimensions, ``FormalProof4FHE.HasteBoots.ConstructedGoldSourceDescriptor.message_length, ``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.entry_good]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius
    [``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.parameters, ``FormalProof4FHE.HasteBoots.NativeGoldBlockCode.Stored.blocks, ``FormalProof4FHE.HasteBoots.NativeGoldBlockCode.Stored.messageBlocks]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube
    [``FormalProof4FHE.HasteBoots.GoldHistoryPublicExtraction.cube, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.origin, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.geometry, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube_eq_analysis
    [``FormalProof4FHE.HasteBoots.GoldHistoryPublicExtraction.cube_eq_analysis, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius_small]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.batch_source_eq_public
    [``FormalProof4FHE.HasteBoots.GoldHistoryPublicExtraction.batch_source_eq_public, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius_small]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.native128_quota
    [``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.queries_128]

-- Native source migration guards.
/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.word

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded_eq_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded_eq_native

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube_eq_logical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube_eq_logical

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.padded_publicCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.padded_publicCube

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.same_address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.same_address

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical_eq_of_role' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical_eq_of_role

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical_append

run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.word
    [``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.parameters, ``FormalProof4FHE.HasteBoots.GoldCommonSourceTable.word]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded
    [``FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource.descriptor, ``FormalProof4FHE.HasteBoots.RectangularMatrixOpeningKernel.extract, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.word, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.radius]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded_eq_native
    [``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.geometry]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical
    [``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded, ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected, ``FormalProof4FHE.HasteBoots.PaddedSourceAddress.logical]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube_eq_logical
    [``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube_eq_analysis, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded_eq_native]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.padded_publicCube
    [``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.decoded_eq_native, ``FormalProof4FHE.HasteBoots.PaddedSourceAddress.padded_source]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.same_address
    [``FormalProof4FHE.HasteBoots.PaddedSourceAddress.same_address]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical_eq_of_role
    [``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.entry_good, ``FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource.source, ``FormalProof4FHE.HasteBoots.RectangularMatrixOpeningKernel.extract]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.logical_append
    [``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected_append]
