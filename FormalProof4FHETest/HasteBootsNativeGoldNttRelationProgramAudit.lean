module
import all FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldNttRelationWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.sampling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.sampling

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.items

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.openings

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized_two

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.sampling,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.openings]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.openings
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.items]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized_requests,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.loop_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized,``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized_two] do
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

namespace NativeGoldNttProgramCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldNttCases
open NativeGoldNttRelationProgram
private def ctx : NativeGoldNttRelationProgram.Context := ⟨tables,parent,shape,co,ev,proof,0,0⟩
private def obligations : NativeGoldNttRelationData.Obligations := ⟨⟨[],by decide⟩,proof.coefficients,proof.evaluations⟩
private def request : NativeGoldNttRelationSampling.Request := ⟨parent,[],0⟩
private def fieldState := NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector [] 0) 0
private def work : NativeGoldNttRelationSampling.Prepared := ⟨⟨1,(digest,digest),parent⟩,⟨request,fieldState,parent⟩,[],⟨parent,[]⟩,obligations⟩
example : (items ctx work).length = 2 := rfl
example : (items ctx work).map (fun item => item.1.1.parameters.queries.val) = [544,545] := rfl
example : (items ctx work).map (fun item => item.1.1.root) = [digest,digest] := rfl
end NativeGoldNttProgramCases
