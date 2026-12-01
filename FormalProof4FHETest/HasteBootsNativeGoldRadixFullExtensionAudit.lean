module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldRadixBindingAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed_bounded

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.comparisonTable_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.tableRows_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed_bounded
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension.completed,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.comparisonTable_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.tableRows_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension.completed,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded,``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed_bounded,``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small,``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeChildParentFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "radix parent framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded,``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed_bounded,``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small,``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.completed] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "radix framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace RadixFullExtensionCases
open FormalProof4FHE.HasteBoots
open NativeGoldRadixCases (cfg)
example : (NativeGoldRadixConstruction.comparisonTable cfg 0).map
    (fun table => (table.val.length,table.val.head?.map (fun row => row.val.length))) = some (512,some 3) := by decide +kernel
example : (NativeGoldRadixConstruction.comparisonTable cfg 7).map
    (fun table => table.val[511]?.map (fun row => row.val.map Fin.val)) = some (some [255,1,1]) := by decide +kernel
example : (NativeGoldRadixConstruction.comparisonTable cfg 8).isNone = true := by decide +kernel
private def repetitions : NativeUsizeMessage.Usize := ⟨2^64-1,by decide⟩
example : (NativeGoldPbsDigits.count 8 cfg.logicalLength repetitions).map Fin.val = some 8 := by decide +kernel
private def bitwise := {cfg with bits := 1}
example : (NativeGoldRadixConstruction.request bitwise 64 63).map (fun request => request.sourceSlots.val.map Fin.val) = some [63,127,128] := by decide +kernel
private def five := {cfg with bits := 5}
example : (NativeGoldRadixConstruction.comparisonTable five 0).map
    (fun table => (table.val.length,table.val.head?.map (fun row => row.val.length))) = some (64,some 3) := by decide +kernel
example : (NativeGoldRadixConstruction.comparisonTable five 12).map
    (fun table => table.val[30]?.map (fun row => row.val.map Fin.val)) = some (some [15,0,0]) := by decide +kernel
example : (NativeGoldRadixConstruction.comparisonTable five 13).isNone = true := by decide +kernel
private def twenty := {cfg with bits := 20}
private def twentyOne := {cfg with bits := 21}
example : (NativeGoldRadixConstruction.tableRows twenty 0).length = 2^21 := by
  rw [NativeGoldRadixConstruction.tableRows_length]
  decide +kernel
example : 2^21 < (NativeGoldRadixConstruction.tableRows twentyOne 0).length := by
  rw [NativeGoldRadixConstruction.tableRows_length]
  decide +kernel
example : (NativeGoldPbsDigits.count twenty.bits twenty.logicalLength twenty.repetitions).map Fin.val = some 4 := by decide +kernel
end RadixFullExtensionCases

end
