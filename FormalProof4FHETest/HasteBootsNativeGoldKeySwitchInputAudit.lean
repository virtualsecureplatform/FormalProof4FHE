module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchTablesAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.Bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.Bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.sampling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.sampling

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.Work' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.Work

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.prepare

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.items

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.openings

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.afterSampling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.afterSampling

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.prepare_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.prepare_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.binding
    [``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector,
     ``FormalProof4FHE.HasteBoots.NativeTranscript.appendBytes]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.prepare
    [``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFold.evaluate,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.program
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.sampling,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.afterSampling]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.openings
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.items]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.compress_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.prepare_spec]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.initialized] do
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

namespace NativeGoldKeySwitchInputCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchCases
open NativeGoldKeySwitchInput
private def table : NativeGoldPackedFold.Table := ⟨3,4,List.replicate 32 (NativeGoldArithmetic.neg 7)⟩
private def ctx : NativeGoldKeySwitchInput.Context := ⟨NativeGoldKeySwitchTableCases.small,tables,parent,table,0,0⟩
example : (OracleProgram.run (binding ctx) world).run.2.length = 1 := by decide +kernel
example : (match (OracleProgram.run (binding ctx) world).run.1 with
    | none => 99
    | some bound => (OracleProgram.run (sampling ctx bound) world).run.2.length) = 1 := by decide +kernel
example (single : NativeGoldPcsProgram.Scheduler Unit) :
    (match (OracleProgram.run (program ctx single ()) world).run.1 with | .sampling _ _ => true | _ => false) = true := by rfl
end NativeGoldKeySwitchInputCases
