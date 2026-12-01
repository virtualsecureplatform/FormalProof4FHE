module
import all FormalProof4FHE.HasteBoots.NativeGoldProfileParent
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldProfileConstructionAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.idInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.idInput

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.identifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.identifier

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.typedPrime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.typedPrime

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicNtt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicNtt

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicPhases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicPhases

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicZero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicZero

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicColumns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicColumns

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.scheduled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.scheduled

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.parent

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.start

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.identifier_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.identifier_exact

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.idInput_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.idInput_injective

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.start_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.start_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.parent_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.parent_profile

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileParent.constructed_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileParent.constructed_parent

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.identifier
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.idInput]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.parent
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.scheduled,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profileCodec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.scheduled
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.atomicColumns,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.typedPrime]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.constructed_parent
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.start_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.build_spec]

namespace NativeGoldProfileParentCases
open FormalProof4FHE.HasteBoots
open NativeGoldProfileCases
open NativeGoldProfileParent
private def digest : NativeRootMessage.Digest := fun _ => 0
private def world : InputIndexedOracle.World := fun _ => 0
example : (idInput profile).take 32 = NativeTranscript.utf8 "HasteBoots classical profile v1" ++ [5] := by decide +kernel
example : (OracleProgram.run (start profile) world).run.2.length = 1 := by decide +kernel
example : (OracleProgram.run (start {profile with prime := ⟨[],by decide⟩}) world).run.2 = [] := by decide +kernel
example : (OracleProgram.run (start profile) world).run.1.map (fun parent => parent.input) = some
    (NativeTranscript.appendBytes (atomicColumns (typedPrime digest)) (NativeTranscript.utf8 "classical trusted profile")
      (NativeGoldProfileWire.profileCodec.encode profile)).input := by decide +kernel
example : (scheduled 5 digest).input ≠ (scheduled 4 digest).input := by decide +kernel
example : idInput profile ≠ idInput {profile with version := 4} := by decide +kernel
end NativeGoldProfileParentCases
