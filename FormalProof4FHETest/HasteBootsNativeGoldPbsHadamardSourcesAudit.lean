module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.native_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.native_order

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered_evaluation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered_evaluation

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered_key

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.build

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.build_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.build_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.source_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.source_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.evaluation_getter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.evaluation_getter

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.key_getter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.key_getter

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.native_order
    [``List.interleave_ofFn_ofFn_odd]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.evaluation_getter
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.build_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered_evaluation]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.key_getter
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.build_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.ordered_key]

namespace NativeGoldPbsHadamardSourcesCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsHadamardSources
private def evaluation : NativeBrakedownContext.Parameters Nat := ⟨19,4,9,544,11⟩
private def key : NativeBrakedownContext.Parameters Nat := ⟨19,4,10,545,22⟩
private def roots (words : NativePrefixCodec.Vector InputIndexedOracle.Byte) : NativePrefixCodec.Vector NativeRootMessage.Digest :=
  ⟨words.val.map (fun word => fun _ => word),by simpa only [List.length_map] using words.property⟩
private def evaluations := roots ⟨[7,8],by decide⟩
private def keys := roots ⟨[7],by decide⟩
private def summary (sources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle Nat)) :=
  sources.val.map (fun source => (source.parameters.code,source.parameters.leftVariables.val,source.root 0))
example : (build 1 evaluation key evaluations keys).map summary = some [(11,9,7),(22,10,7),(11,9,8)] := by decide +kernel
example : (build 1 evaluation key (roots ⟨[7,7],by decide⟩) keys).map summary =
    some [(11,9,7),(22,10,7),(11,9,7)] := by decide +kernel
example : (build 0 evaluation key keys (roots ⟨[],by decide⟩)).map summary = some [(11,9,7)] := by decide +kernel
example : (build 1 evaluation key keys keys).isNone = true := by decide +kernel
example : (build 1 evaluation key evaluations evaluations).isNone = true := by decide +kernel
example : ordered 2 (fun index => 10+index.val) (fun index => 20+index.val) = [10,20,11,21,12] := by decide +kernel
end NativeGoldPbsHadamardSourcesCases
