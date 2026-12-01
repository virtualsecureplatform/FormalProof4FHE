module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldNttRelationWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.Context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.Context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.Prefix' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.Prefix

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.Prefix.outcome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.Prefix.outcome

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.handoff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.handoff

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.prefixProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.prefixProgram

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.items' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.items

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.tailProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.tailProgram

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.afterPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.afterPrefix

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.handoff_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.handoff_spec

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.continue_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.continue_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.prefix_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.prefix_counts

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized_shape

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized_counts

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.program
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.prefixProgram,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.afterPrefix]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.prefixProgram
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.afterPrefix
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.handoff,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.tailProgram]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.items
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicSources,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.retained]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.prefix_counts,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized_counts
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized_shape,
     ``FormalProof4FHE.HasteBoots.NativePrimeRequest.finished_gold_exact]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized_shape,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized_counts] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized NTT endpoint assumes an independent transform, geometry, draw, authentication or security certificate"

namespace ConstructedGoldClassicalNttCases
variable (profile : FormalProof4FHE.HasteBoots.NativeGoldProfileWire.Profile)
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalNttEntry
example : handoff (ConstructedGoldClassicalPbsEntry.Outcome.profileUnavailable (Memory := Unit) .atomicBytes) = none := rfl
example : handoff (ConstructedGoldClassicalPbsEntry.Outcome.ran (Memory := Unit) profile NativeGoldClassicalPbsEntry.Outcome.fieldRejected) = none := rfl
end ConstructedGoldClassicalNttCases
