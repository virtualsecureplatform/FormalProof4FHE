module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.shared

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.payload' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.payload

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.append

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.Bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.Bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding_origin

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checkTasks,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.tasks,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.digits,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.dimensions,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicKey,
     ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.shared,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.privateCounts,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.collect,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.append]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.payload
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.keyCodec,
     ``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.rowCodec,
     ``FormalProof4FHE.HasteBoots.NativeFieldWire.gold,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.rootsCodec]

namespace NativeGoldKeySwitchBindingCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchCases
open NativeGoldKeySwitchBinding
example : (OracleProgram.run (binding parent input) world).run.1.isSome = true := by decide +kernel
example : hashInputs (OracleProgram.run (binding parent input) world).run.2 =
    [NativeGoldPbsParameters.contextInput (parameters 0),NativeGoldPbsParameters.contextInput (parameters 1),
     NativeGoldPbsParameters.contextInput (parameters 2),NativeGoldPbsParameters.contextInput (parameters 3),
     NativeGoldPbsParameters.contextInput (parameters 4),NativeGoldPbsParameters.contextInput (parameters 2),
     NativeGoldPbsParameters.contextInput (parameters 5)] ++ (List.ofFn parameters).map NativeGoldPbsParameters.contextInput := by decide +kernel
example : (OracleProgram.run (binding parent {input with proof := {proof with coefficients := roots 13}}) world).run.2.length = 7 := by decide +kernel
example : (OracleProgram.run (binding parent {input with key := {input.key with context := fun _ => 1}}) world).run.2.length = 6 := by decide +kernel
example : (OracleProgram.run (binding parent {input with accumulator := words 2047}) world).run.2.length = 5 := by decide +kernel
example : (OracleProgram.run (binding parent {input with parameters := fun i => if i.val = 3 then {parameters i with width := 8} else parameters i}) world).run.2.length = 3 := by decide +kernel
private def lazyAccumulator : NativeLookupRequestWire.Row :=
  ⟨⟨NativeFields.goldilocksModulus,by decide⟩::List.replicate 2047 0,by rw [List.length_cons,List.length_replicate]; decide⟩
example : (payload {input with accumulator := lazyAccumulator} ⟨[],by decide⟩).length ≠ (payload input ⟨[],by decide⟩).length := by decide +kernel
end NativeGoldKeySwitchBindingCases
