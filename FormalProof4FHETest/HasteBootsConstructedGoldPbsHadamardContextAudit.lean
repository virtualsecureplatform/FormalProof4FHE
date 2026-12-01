module
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.logicalLength' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.logicalLength

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.logical_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.logical_length

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.input

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.geometry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.retained_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.retained_sources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.references' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.references

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.collected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.collected

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.digits_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.digits_eight

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.initialized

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.input
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.logicalLength]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.retained_sources
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.build_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.collected
    [``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.retained_sources,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.entry_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldParameterStore.collect,
     ``FormalProof4FHE.HasteBoots.NativeGoldParameterStore.registry]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.collected,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.digits_eight,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.initialized]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized PBS gate assumes an independent schema, geometry, draw, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single PBS gate uses an initialized batch execution endpoint"

namespace ConstructedGoldPbsHadamardContextCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldPbsHadamardContext
example : logicalLength.val = 1024*1024*2 := by decide +kernel
example (bundle : ClassicalGoldRoleBundle.Bundle) (repetitions : NativeUsizeMessage.Usize)
    (evaluations keys : NativePrefixCodec.Vector NativeRootMessage.Digest) :
    (input bundle 8 repetitions evaluations keys).evaluations =
      (ClassicalGoldRoleBundle.entry bundle 0).initialized.parameters ∧
    (input bundle 8 repetitions evaluations keys).key =
      (ClassicalGoldRoleBundle.entry bundle 0).initialized.parameters := ⟨rfl,rfl⟩
example (sources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) :
    (references sources).val.length = sources.val.length := List.length_map _
end ConstructedGoldPbsHadamardContextCases
