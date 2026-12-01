module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchInputAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.inputContext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.inputContext

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Prepared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Prepared

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.links' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.links

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.nttProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.nttProgram

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.productContext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.productContext

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.productContext_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.productContext_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterNTT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterNTT

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterInput

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterBinding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterBinding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.links_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.links_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterNTT_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterNTT_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterInput_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterInput_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterBinding_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterBinding_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterBinding]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterBinding
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttCounts,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.input,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.program]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.links
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicKey,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.nttProgram
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttItems]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.productContext
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productShape,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productSources]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.afterNTT
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.productContext,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationVerification.program]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.public_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.loop_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized key-switch endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldKeySwitchPrefixCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchCases
open NativeGoldKeySwitchPrefix
private def ctx : NativeGoldKeySwitchPrefix.Context := ⟨input,tables,parent,0,0,0⟩
private def single : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def batch : NativeGoldBatchPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
example : (match (OracleProgram.run (program ctx single batch ()) world).run.1 with | .input _ _ (.sampling _ _) => true | _ => false) = true := by decide +kernel
example : (OracleProgram.run (program ctx single batch ()) world).run.2.length = 15 := by decide +kernel
example : (match (OracleProgram.run (program {ctx with input := {input with proof := {proof with ntt := ⟨[],by decide⟩}}} single batch ()) world).run.1 with
    | .countsRejected _ => true | _ => false) = true := by decide +kernel
example : (OracleProgram.run (program {ctx with input := {input with proof := {proof with ntt := ⟨[],by decide⟩}}} single batch ()) world).run.2.length = 13 := by decide +kernel
end NativeGoldKeySwitchPrefixCases
