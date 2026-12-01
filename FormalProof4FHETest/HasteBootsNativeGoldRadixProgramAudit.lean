module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixProgram
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldRadixBindingAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.LookupProof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.LookupProof

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Proof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Proof

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Runtime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Runtime

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.linearContext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.linearContext

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Reached' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Reached

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.lookupContext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.lookupContext

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterLinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterLinear

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterBinding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterBinding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterLinear_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterLinear_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterBinding_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterBinding_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Completed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Completed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized_lookup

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterLinear
    [``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.lookupContext]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterBinding
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.relations,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterLinear]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterBinding]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized_lookup
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_batches_origin]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized,``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized_lookup] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized radix endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldRadixProgramCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldRadixCases
open NativeGoldRadixProgram
private def lookupProof : LookupProof := ⟨⟨⟨[],by decide⟩,by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,
  ⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
private def proof : Proof := ⟨roots 9,⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,lookupProof⟩
private def runtime : Runtime := ⟨⟨fun _ => false,fun _ => false,fun _ => none⟩,0,0,0,0,0⟩
private def ctx : NativeGoldRadixProgram.Context := ⟨input,parent,proof,runtime⟩
private def single : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def batch : NativeGoldBatchPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def phase : Outcome Unit → Nat
  | .assemblyUnavailable _ => 1
  | .linear _ _ _ (.sampling _ _) => 2
  | .lookup _ _ => 3
  | _ => 0
example : phase (OracleProgram.run (program ctx single batch ()) world).run.1 = 2 := by decide +kernel
example : (OracleProgram.run (program ctx single batch ()) world).run.2.length = 30 := by decide +kernel
example : phase (OracleProgram.run (program {ctx with proof.borrowRoots := roots 8} single batch ()) world).run.1 = 1 := by decide +kernel
example : (OracleProgram.run (program {ctx with proof.borrowRoots := roots 8} single batch ()) world).run.2.length = 11 := by decide +kernel
end NativeGoldRadixProgramCases
