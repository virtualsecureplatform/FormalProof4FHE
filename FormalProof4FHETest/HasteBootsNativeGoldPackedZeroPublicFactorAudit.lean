module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.query_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.query_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.coordinates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.coordinates_rebuild' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.coordinates_rebuild

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.pointWords' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.pointWords

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.pointWords_rebuild' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.pointWords_rebuild

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.mixingWords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.mixingWords

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.mixingWords_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.mixingWords_rebuild

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.query_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.challenge_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.chain_at]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.coordinates_rebuild
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.coordinates]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.pointWords_rebuild
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.coordinates_rebuild]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.mixingWords_rebuild
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.flatten_ofFn,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.coordinates_rebuild]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.query_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.native_fold_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.pointWords_rebuild,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.mixingWords_rebuild,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.related_right]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.query_valid, ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.After,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Before,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.FirstRun,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.FieldValid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized packed endpoint assumes an independent geometry, progress, draw, polynomial or security certificate"
