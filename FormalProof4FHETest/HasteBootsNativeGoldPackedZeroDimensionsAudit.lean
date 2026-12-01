module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.mapM_related' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.mapM_related

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.related_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.related_right

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.zip_members' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.zip_members

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.preflight_geometry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.preflight_geometry

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.equalityPoints_dimensions' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.equalityPoints_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.initial_dimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.initial_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.initialBatch_dimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.initialBatch_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.evaluate_dimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.evaluate_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.update_dimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.update_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.claims_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.claims_related

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.claims_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.claims_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.checked_matrix_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.checked_matrix_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.challenge_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.challenge_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.packet_related' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.packet_related

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.checked_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.checked_related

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.preflight_geometry
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.checkInstances_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.equalityPoints_dimensions
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.equalityPoints]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.initialBatch_dimensions
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.initial_dimensions]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.update_dimensions
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.evaluate_dimensions]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.claims_related
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.mapM_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.evaluate]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.challenge_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.build,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.checked_matrix_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.packet_related
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect_related]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.checked_related
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkRound,
     ``List.forall₂_iff_zip]
