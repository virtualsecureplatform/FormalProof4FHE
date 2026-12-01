module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsParameters
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.Roles' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.Roles

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.stages' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.stages

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.retained

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.main' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.main

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.finalSources' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.finalSources

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.setupRoles' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.setupRoles

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.collect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.collect

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicSources' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicSources

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicKey

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contextInput' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contextInput

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.context_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.context_exact

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.original_roles' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.original_roles

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.collect_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.collect_order

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.public_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.public_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.public_getter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.public_getter

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.retained_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.retained_getter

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicKey
    [``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicSources]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.context_exact
    [``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context_success]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.public_origin
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicKey]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts_origin
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.collect_order]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.retained
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.stages]

namespace NativeGoldPbsEntryCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsSetupWire
open NativeGoldPbsParameters
private def code : NativeGoldBlockCode.Stored := ⟨2,4,1,32,NativeBrakedownContext.modulus,1⟩
private def pp : Roles := fun index =>
  let geometry : NativeUsizeMessage.Usize × NativeUsizeMessage.Usize × NativeUsizeMessage.Usize :=
    if index.val = 5 then (21,3,10) else if index.val = 16 then (11,3,5)
    else if 11 ≤ index.val then (9,4,4) else (19,4,9)
  ⟨geometry.1,geometry.2.1,geometry.2.2,⟨544+index.val,by have := index.isLt; omega⟩,code⟩
private def world : InputIndexedOracle.World := fun _ => 0
private def digest : NativeRootMessage.Digest := fun _ => 0
private def roots (count : NativeUsizeMessage.Usize) : NativePrefixCodec.Vector NativeRootMessage.Digest :=
  ⟨List.replicate count.val digest,by simpa only [List.length_replicate] using count.isLt⟩
private def words (count : NativeUsizeMessage.Usize) : NativePrefixCodec.Vector NativeFieldRepresentation.GoldWord :=
  ⟨List.replicate count.val 0,by simpa only [List.length_replicate] using count.isLt⟩
private def cfg : NativeGoldPbsSetupWire.Config := ⟨1024,728,8,5,1,1⟩
private def setup : Setup := ⟨cfg,⟨roots 16,digest,1024,728,8⟩,⟨⟨1024,728,5,1⟩,digest,roots 13⟩⟩
private def sources : Sources := ⟨roots 17,roots 17,roots 2,roots 4,words 2048⟩
private def statement : Statement := ⟨words 728,0,words 728,0,words 728,0⟩
private def parent : NativeTranscript.Transcript := ⟨[42],digest⟩
private def hashInputs (observations : List NativeTranscript.Observation) : List InputIndexedOracle.Input :=
  observations.map (fun observation => match observation with | .hash input _ => input | _ => [])
example : (OracleProgram.run (contexts pp) world).run.2.length = 17 := by decide +kernel
example : hashInputs (OracleProgram.run (contexts pp) world).run.2 = List.ofFn (fun index => contextInput (pp index)) := by decide +kernel
example : (OracleProgram.run (publicKey (pp 2) digest (roots 16)) world).run.1.map
    (fun sources => sources.val.length) = some 16 := by decide +kernel
example : (OracleProgram.run (publicKey (pp 2) (fun _ => 1) (roots 16)) world).run.1.isNone = true := by decide +kernel
example : (OracleProgram.run (publicKey (pp 2) digest (roots 16)) world).run.2.length = 1 := by decide +kernel
example : (publicSources (pp 2) (roots 16)).val.map (fun oracle => oracle.root 0) = List.replicate 16 0 := by decide +kernel
example : (publicSources (pp 2) (roots 16)).val.map (fun oracle => oracle.parameters.queries.val) = List.replicate 16 546 := by decide +kernel
end NativeGoldPbsEntryCases
