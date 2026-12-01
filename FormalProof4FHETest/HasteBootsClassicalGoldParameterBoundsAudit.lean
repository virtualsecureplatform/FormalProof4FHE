module
import all FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_arity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_arity

/-- info: 'FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_width

/-- info: 'FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity

/-- info: 'FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width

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
  requires ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_arity
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.entry_variables]
  requires ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_width
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.target]
  requires ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity
    [``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_arity]
  requires ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width
    [``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_width]
  for name in [``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_arity,``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_width,``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity,``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound,
        `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.trace_extension, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes,
        `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked native framing uses an independent proof-size domain, probability theorem or obsolete arithmetic"

noncomputable section
namespace ClassicalGoldParameterBoundsCases
open FormalProof4FHE.HasteBoots
example : (List.finRange 4).map (fun index => NativeBrakedownCalibration.roleVariables .goldilocks (ClassicalGoldDescriptor.calibrationRole index)) =
    [19,21,9,11] := by decide +kernel
example : (List.finRange 4).map (fun index => NativeBrakedownCalibration.testWidth .goldilocks (ClassicalGoldDescriptor.calibrationRole index)) =
    [4,3,4,3] := by decide +kernel
-- The final-key and final-coefficient roles retain the same original object.
example (bundle : ClassicalGoldRoleBundle.Bundle) : ClassicalGoldRoleBundle.parameters bundle .finalKey =
    ClassicalGoldRoleBundle.parameters bundle .finalCoefficients := rfl
end ClassicalGoldParameterBoundsCases
end
