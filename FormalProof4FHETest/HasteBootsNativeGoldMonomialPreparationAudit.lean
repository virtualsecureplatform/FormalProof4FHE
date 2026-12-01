module
import all FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldMonomialWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.Start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.Start

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.afterBinding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.afterBinding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.items

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.nttProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.nttProgram

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.after_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.afterBinding]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.afterBinding
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.counts,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.bindRoots,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicSources,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.nttProgram
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.items]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.loop_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized monomial endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldMonomialPreparationCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldMonomialCases
open NativeGoldMonomialPreparation
private def ctx : NativeGoldMonomialPreparation.Context := ⟨tables,parent,plan,pp 10,coefficients,proof,0,0,0⟩
example : (match (OracleProgram.run (program ctx) world).run.1 with | .prepared _ => true | _ => false) = true := by decide +kernel
example : hashInputs (OracleProgram.run (program ctx) world).run.2 =
    [NativeGoldPbsParameters.contextInput (pp 6),NativeGoldPbsParameters.contextInput (pp 7),NativeGoldPbsParameters.contextInput (pp 10)] := by decide +kernel
example : (match (OracleProgram.run (program {ctx with proof := {proof with ntt := ⟨[],by decide⟩}}) world).run.1 with | .countsRejected _ => true | _ => false) = true := by decide +kernel
example : (OracleProgram.run (program {ctx with proof := {proof with ntt := ⟨[],by decide⟩}}) world).run.2.length = 3 := by decide +kernel
example : (match (OracleProgram.run (program ctx) world).run.1 with
    | .prepared start => start.evaluations.val.map (fun source => source.parameters.queries.val)
    | _ => []) = [554,554] := by decide +kernel
end NativeGoldMonomialPreparationCases
