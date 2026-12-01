module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.initial_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.initial_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.PreparedValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.PreparedValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.prepare_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.prepare_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.after_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.after_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.tick_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.tick_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.execute_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.execute_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.guards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.guards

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.execute_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.tick_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.execute_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.initial_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.guards
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.beginTail_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata_spec]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.guards] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.expression,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized endpoint assumes an independent metadata, expression, polynomial, progress, tail-guard, authentication or security certificate"

namespace NativeGoldSingleTailGuardsCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
private def shape : NativeGoldPackedShape.Shape := ⟨2,1,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def first : NativeGoldPackedZeroWire.First := ⟨[⟨[0,0],by decide⟩],by decide⟩
private def proof : NativeGoldPackedZeroWire.Instance := ⟨first,⟨[⟨[0,0,0],by decide⟩],by decide⟩⟩
private def bad : NativeGoldPackedZeroWire.Instance := ⟨first,⟨[⟨[0,0],by decide⟩],by decide⟩⟩
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def world : InputIndexedOracle.World := fun _ => 0
private def trialMachine (fuel : ℕ) (proof : NativeGoldPackedZeroWire.Instance) :=
  (execute shape proof fuel (initial parent shape proof) world).1
example : (trialMachine 6 bad).tailBound = false := by decide +kernel
example : (trialMachine 6 bad).inner.draws.length = 2 := by decide +kernel
example : (trialMachine 7 bad).tailBound = false := by decide +kernel
example : (match (trialMachine 7 bad).inner.control with | .failed .invalidPacket => true | _ => false) = true := by decide +kernel
example : (tickExecute shape bad (trialMachine 6 bad) world).2 = [] := by decide +kernel
example : (trialMachine 7 proof).tailBound = true := by decide +kernel
example : (trialMachine 7 proof).inner.draws.length = 2 := by decide +kernel
private def pair : NativeGoldCoefficientsQuery.Pair := ⟨⟨1,[1]⟩,⟨1,[0]⟩⟩
private def claim : NativeGoldPackedZeroVerifier.Subclaim := ⟨[pair,pair],[0],[0]⟩
private theorem finished : (trialMachine 10 proof).inner.control = .finished [claim] := by rfl
example : ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
    proof.rest.val.length = info.reduced.numVariables.val ∧
    ∀ message ∈ proof.rest.val, message.val.length = info.tailDegree+1 :=
  NativeGoldSingleTailGuards.guards parent shape proof 10 world [claim] finished
end NativeGoldSingleTailGuardsCases
