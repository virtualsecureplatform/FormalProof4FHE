module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleRoundDataAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.wordVector' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.wordVector

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.wordVector_rebuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.wordVector_rebuild

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.fieldVector_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.fieldVector_rebuild

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.Contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.Contract

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.fieldVector_rebuild
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.wordVector_rebuild]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.guards,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.completed_round,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.round_polynomial,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning.semantic,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial_degree]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.initialized] do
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

namespace NativeGoldRoundMeaningCases
open FormalProof4FHE.HasteBoots
open NativeGoldRoundCases
open NativeGoldSingleZeroVerifier
open NativeFieldRepresentation (goldValue)
private theorem meaning_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output)
    (position : ℕ) (entry : NativeGoldPackedZeroVerifier.CompletedRound) (found : machine.inner.rounds[position]? = some entry) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
      ∃ admitted : NativeGoldPackedShape.Admitted shape,
        NativeGoldSingleRoundMeaning.Contract world shape proof position entry info admitted := by
  subst machine
  exact NativeGoldSingleRoundMeaning.initialized parent shape proof fuel world output finished position entry found
example : (NativeGoldPackedZeroPreflight.metadata shape).map (fun info => info.tailDegree) = some 2 := by decide +kernel
example : NativeGoldPackedBatchUpdate.evaluate ⟨[2,0,0],by decide⟩ [2] = some [0] := by decide +kernel
example : (NativeGoldBaseInterpolation.interpolate [2,0,0] 3).map goldValue = some 2 := by decide +kernel
example : second.pair.zero.values.map goldValue = [-1] := by decide +kernel
example : second.pair.one.values.map goldValue = [2] := by decide +kernel
example : ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
    ∃ admitted : NativeGoldPackedShape.Admitted shape,
      NativeGoldSingleRoundMeaning.Contract world shape proof 1 second info admitted :=
  meaning_from_machine parent shape proof 13 world machine rfl output finished 1 second secondAt
end NativeGoldRoundMeaningCases
