module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchBindingAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.preflight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.preflight

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.completed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.preflight
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.digits_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.preflight]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.binding]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.preflight,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.binding,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.completed] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initial framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.preflight,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.binding,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds.completed] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "initial framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace KeySwitchPublicKeyBoundsCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchCases (input)
open NativeGoldPbsEntryCases (world parent roots)
open OracleProgram (run)
private def count := (run (NativeGoldKeySwitchBinding.preflight input) world).run.1.get (by decide +kernel)
private theorem checked : (run (NativeGoldKeySwitchBinding.preflight input) world).run.1 = some count :=
  (Option.some_get (by decide +kernel)).symm
example : input.key.roots.val.length ≤ 64 := NativeGoldKeySwitchPublicKeyBounds.preflight input world count checked
private def bound := (run (NativeGoldKeySwitchBinding.binding parent input) world).run.1.get (by decide +kernel)
private theorem computed : (run (NativeGoldKeySwitchBinding.binding parent input) world).run.1 = some bound :=
  (Option.some_get (by decide +kernel)).symm
example : input.key.roots.val.length ≤ 64 := NativeGoldKeySwitchPublicKeyBounds.binding parent input world bound computed
example : (run (NativeGoldKeySwitchBinding.preflight {input with key := {input.key with roots := roots 14}}) world).run.1.isNone = true := by decide +kernel
end KeySwitchPublicKeyBoundsCases

end
