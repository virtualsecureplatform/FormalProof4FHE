module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearProgram
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldLinearWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Prepared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Prepared

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.queryProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.queryProgram

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.items

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.openings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.openings

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.afterQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.afterQuery

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized_count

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.queryProgram,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.afterQuery]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.afterQuery
    [``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.counts,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.check,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.openings]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.openings
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.items]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized,``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized_count] do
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

namespace NativeGoldLinearProgramCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldLinearCases
open NativeGoldLinearProgram
private def choose : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def ctx : NativeGoldLinearProgram.Context := ⟨⟨fun _ => false,fun _ => false,fun _ => none⟩,parent,sources,relations,proof,0,0⟩
private def phase : Outcome Unit → Nat
  | .sampling _ _ => 1
  | .countsRejected _ => 2
  | .identityRejected _ => 3
  | .verification _ _ => 4
  | _ => 0
example : phase (OracleProgram.run (program ctx choose ()) world).run.1 = 1 := by decide +kernel
example : phase (OracleProgram.run (program {ctx with proof.values := ⟨[],by decide⟩} choose ()) world).run.1 = 1 := by decide +kernel
example : (OracleProgram.run (program {ctx with proof.values := ⟨[],by decide⟩} choose ()) world).run.2.length = 2 := by decide +kernel
example : phase (OracleProgram.run (program {ctx with proof.values := ⟨[],by decide⟩,fieldFuel := 2} choose ()) world).run.1 = 2 := by decide +kernel
end NativeGoldLinearProgramCases
