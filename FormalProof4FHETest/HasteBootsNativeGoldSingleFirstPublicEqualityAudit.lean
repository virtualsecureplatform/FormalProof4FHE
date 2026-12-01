module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleFirstDataAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.onTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.onTail


/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.Contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.Contract


/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.initialized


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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.query_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.contract_factor,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning.mixing_getters]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.initialized] do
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
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.SourceIdentity,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.Recovery,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized first endpoint assumes independent polynomial, metadata, draw, mixing, source or authentication certificates"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single first endpoint uses an initialized batch execution endpoint"

namespace NativeGoldFirstPublicEqualityCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
open NativeGoldFirstCases
open NativeFieldRepresentation (goldValue)
private theorem public_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished [claim]) :
    NativeGoldSingleFirstPublicEquality.Contract world shape proof machine.inner claim := by
  subst machine
  exact NativeGoldSingleFirstPublicEquality.initialized parent shape proof fuel world claim finished
example : returnedClaim.equality.map goldValue = [0,0] := by decide +kernel
example : NativeGoldPackedExpression.evaluate shape [⟨[1,1],by decide⟩] = some [1,1] := by decide +kernel
example : NativeGoldPackedTerminal.check shape returnedClaim [⟨[1,1],by decide⟩] = true := by decide +kernel
example : NativeGoldSingleFirstPublicEquality.Contract world shape proof machine.inner returnedClaim :=
  public_from_machine parent shape proof 12 world machine rfl returnedClaim single_finished
end NativeGoldFirstPublicEqualityCases
