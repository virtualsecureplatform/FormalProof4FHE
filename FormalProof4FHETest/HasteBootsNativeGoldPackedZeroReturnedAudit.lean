module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.contract_of_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.contract_of_finished

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.individual_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.individual_rounds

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.contract_of_finished
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.claims_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.claims_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.evaluate_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.preflight_geometry,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute_terminal,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.execute_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.initial_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.contract_of_finished]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.chain_at,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.completed_draw]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.individual_rounds
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.chain_counts_at,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.packet_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.checked_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update_related]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned, ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round, ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.individual_rounds] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.After,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Before,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.FirstRun,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.FieldValid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized packed endpoint assumes an independent geometry, progress, draw, polynomial or security certificate"

namespace NativeGoldPackedReturnedCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedZeroVerifier
open NativeGoldPackedZeroWire (Statement Proof Instance First Row)
private def shape : NativeGoldPackedShape.Shape := ⟨3,2,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def first : First := ⟨[⟨[0,0,0,0],by decide⟩,⟨[0,0,0,0],by decide⟩],by decide⟩
private def row : Row := ⟨[0,0,0,0,0,0,0],by decide⟩
private def badRow : Row := ⟨[1,0,0,0,0,0,0],by decide⟩
private def certificate : Instance := ⟨first,⟨[row,row],by decide⟩⟩
private def badCertificate : Instance := ⟨first,⟨[row,badRow],by decide⟩⟩
private def statement : Statement := ⟨[shape,shape],by decide⟩
private def proof : Proof := ⟨[certificate,certificate],by decide⟩
private def badProof : Proof := ⟨[certificate,badCertificate],by decide⟩
private def transcript : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def world : InputIndexedOracle.World := fun _ => 0
private def machine (fuel : ℕ) (proof : Proof) := (execute statement proof fuel (initial transcript statement proof) world).1
private def finished (machine : Machine) : Bool := match machine.control with | .finished _ => true | _ => false
private def outputs (machine : Machine) : Option (List Subclaim) := match machine.control with | .finished claims => some claims | _ => none
example : finished (machine 25 proof) = true := by decide +kernel
example : (outputs (machine 25 proof)).map List.length = some 2 := by decide +kernel
example : (outputs (machine 25 proof)).map (List.map (fun claim => claim.query.length)) = some [3,3] := by decide +kernel
example : (outputs (machine 25 proof)).map (List.map (fun claim => claim.expected.length)) = some [2,2] := by decide +kernel
example : (outputs (machine 25 proof)).map (List.map (fun claim => claim.equality.length)) = some [2,2] := by decide +kernel
example : (machine 25 proof).draws.map (fun draw => draw.request.count.val) = [4,4,6,2,2] := by decide +kernel
example : (machine 25 proof).rounds.map (fun entry => entry.packet.round.val) = [0,1] := by decide +kernel
example : (machine 25 proof).rounds.map (fun entry => entry.packet.messages.val.length) = [2,2] := by decide +kernel
example : (machine 25 proof).rounds.map (fun entry => entry.priorExpected.length) = [2,2] := by decide +kernel
example : (machine 25 proof).rounds.map (fun entry => entry.expected.length) = [2,2] := by decide +kernel
example : (execute statement proof 25 (initial transcript statement proof) world).2.length = 33 := by decide +kernel
example : (match (machine 22 badProof).control with | .failed .recurrence => true | _ => false) = true := by decide +kernel
example : (machine 22 badProof).draws.map (fun draw => draw.request.count.val) = [4,4,6,2] := by decide +kernel
example : (machine 22 badProof).rounds.map (fun entry => entry.packet.round.val) = [0] := by decide +kernel
example : (tickExecute statement badProof (machine 21 badProof) world).2 = [] := by decide +kernel
example : NativeGoldPackedZeroVerifier.equalityPoints 2 2 [1,2,3,4] = [[1,2],[3,4]] := by decide +kernel
example : NativeGoldPackedZeroVerifier.equalityPoints 2 0 [] = [[],[]] := by decide +kernel
example : NativeGoldPackedZeroVerifier.equalityPoints 0 2 [] = [] := by decide +kernel
end NativeGoldPackedReturnedCases
