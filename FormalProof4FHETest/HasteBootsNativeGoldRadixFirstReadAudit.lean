module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.completed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterBinding,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterLinear]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.requests_repetitions,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.completed]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log,``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.completed] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.ScalarProofFraming.roundDomain_of_bytes, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "first-read source selection uses independent proof bytes, probability claims or obsolete arithmetic"
