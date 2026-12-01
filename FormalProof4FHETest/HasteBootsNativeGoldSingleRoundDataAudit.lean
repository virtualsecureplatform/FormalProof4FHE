module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.chain_widths_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.chain_widths_at

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.chain_widths_at
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.update_dimensions]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.completed_round,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.chain_widths_at,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.packet_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.checked_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update_related]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.Recovery,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized round endpoint assumes independent polynomial, metadata, draw, raw-round, healing or authentication certificates"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.individual_rounds] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single round endpoint uses an initialized batch execution endpoint"

namespace NativeGoldRoundCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
private theorem raw_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output)
    (position : ℕ) (entry : NativeGoldPackedZeroVerifier.CompletedRound) (found : machine.inner.rounds[position]? = some entry) :
    ∃ message prior next, NativeGoldSingleRoundData.Facts shape proof position entry message prior next := by
  subst machine
  exact NativeGoldSingleRoundData.initialized parent shape proof fuel world output finished position entry found
private def shape : NativeGoldPackedShape.Shape := ⟨3,1,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def proof : NativeGoldPackedZeroWire.Instance :=
  ⟨⟨[⟨[0,0],by decide⟩],by decide⟩,⟨[⟨[0,0,2],by decide⟩,⟨[2,0,0],by decide⟩],by decide⟩⟩
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def world : InputIndexedOracle.World
  | .inl (_,offset) => if offset%8 = 0 then 2 else 0
  | .inr _ => 0
private def machine := (execute shape proof 13 (initial parent shape proof) world).1
private def claimsOf (control : NativeGoldPackedZeroVerifier.Control) : List NativeGoldPackedZeroVerifier.Subclaim :=
  match control with | .finished claims => claims | _ => []
private theorem finished_of_flag (control : NativeGoldPackedZeroVerifier.Control)
    (reached : (match control with | .finished _ => true | _ => false) = true) :
    control = .finished (claimsOf control) := by
  cases control with
  | finished claims => rfl
  | ready phase => cases reached
  | sampling request field => cases reached
  | failed reason => cases reached
private def output := claimsOf machine.inner.control
private theorem finished : machine.inner.control = .finished output :=
  finished_of_flag machine.inner.control (by decide +kernel)
private def first : NativeGoldPackedZeroVerifier.CompletedRound := machine.inner.rounds[0]'(by decide +kernel)
private def second : NativeGoldPackedZeroVerifier.CompletedRound := machine.inner.rounds[1]'(by decide +kernel)
private theorem firstAt : machine.inner.rounds[0]? = some first := List.getElem?_eq_getElem (by decide +kernel)
private theorem secondAt : machine.inner.rounds[1]? = some second := List.getElem?_eq_getElem (by decide +kernel)
example : first.priorExpected = [[0]] := by decide +kernel
example : first.expected = [[2]] := by decide +kernel
example : second.priorExpected = [[2]] := by decide +kernel
example : second.expected = [[0]] := by decide +kernel
example : second.challenges = [2] := by decide +kernel
example : first.packet.round.val = 0 ∧ second.packet.round.val = 1 := by decide +kernel
example : second.packet.messages.val.map (fun row => row.val) = [[2,0,0]] := by decide +kernel
example : first.expected = second.priorExpected := by decide +kernel
example : ∃ message prior next, NativeGoldSingleRoundData.Facts shape proof 1 second message prior next :=
  raw_from_machine parent shape proof 13 world machine rfl output finished 1 second secondAt
private def badProof : NativeGoldPackedZeroWire.Instance :=
  {proof with rest := ⟨[⟨[0,0,2],by decide⟩,⟨[1,0,0],by decide⟩],by decide⟩}
private def badMachine (fuel : ℕ) := (execute shape badProof fuel (initial parent shape badProof) world).1
example : (match (badMachine 11).inner.control with | .failed .recurrence => true | _ => false) = true := by decide +kernel
example : (badMachine 11).inner.draws.length = 3 ∧ (badMachine 11).inner.rounds.length = 1 := by decide +kernel
example : (tickExecute shape badProof (badMachine 10) world).2 = [] := by decide +kernel
end NativeGoldRoundCases
