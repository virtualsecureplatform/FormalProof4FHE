module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsHadamardEntryAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.expected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.expected

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized_equality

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.build,
     ``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.retained]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.build_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.start_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equation]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized_equality
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.start_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.initialized_equality]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized_equality] do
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
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "constructed classical prefix assumes an independent polynomial, metadata, geometry, draw, authentication or security certificate"

namespace ConstructedGoldClassicalPbsEntryCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open ConstructedGoldClassicalPbsEntry
example : (expected digest 1 1 setup.br setup.ks).inner.config.n.val = 1024 ∧
    (expected digest 1 1 setup.br setup.ks).inner.config.lwe.val = 728 := by decide +kernel
example : (expected digest 1 1 setup.br setup.ks).inner.config.brBits.val = 8 ∧
    (expected digest 1 1 setup.br setup.ks).inner.config.ksBits.val = 5 := by decide +kernel
end ConstructedGoldClassicalPbsEntryCases
