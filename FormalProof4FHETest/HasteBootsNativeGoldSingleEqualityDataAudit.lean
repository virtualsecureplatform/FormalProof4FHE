module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleEqualityHistoryAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.address

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.address_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.address_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.point_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.point_getter

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.points_flatten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.points_flatten

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.original_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.original_coordinate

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.points_flatten
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.pointWords_rebuild,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.point_getter,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.flatten_ofFn,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.wordVector_rebuild]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.completed_draw,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.equalityPoints_dimensions,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.points_flatten]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.original_coordinate
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.point_getter]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Header,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Recorded,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.Miss,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized equality endpoint assumes independent polynomial, metadata, draw, point-origin, detection or authentication certificates"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single equality endpoint uses an initialized batch execution endpoint"

namespace NativeGoldEqualityDataCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
open NativeGoldEqualityCases
private theorem data_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output) :
    ∃ draw points, NativeGoldSingleEqualityData.Facts world parent shape machine.inner draw points := by
  subst machine
  exact NativeGoldSingleEqualityData.initialized parent shape proof fuel world output finished
private theorem count : points.length = 2 := by decide +kernel
private theorem widths : ∀ point ∈ points, point.length = 2 := by decide +kernel
example : NativeGoldPackedZeroPublicFactor.pointWords 2 2 points count widths 0 1 = 2 := by decide +kernel
example : NativeGoldPackedZeroPublicFactor.pointWords 2 2 points count widths 1 0 = 3 := by decide +kernel
example : points.flatten = [1,2,3,4] := by decide +kernel
example : (NativeGoldSingleEqualityData.address (0 : Fin 2) (1 : Fin 2)).val = 1 ∧
    (NativeGoldSingleEqualityData.address (1 : Fin 2) (0 : Fin 2)).val = 2 := by decide +kernel
example : ∃ draw points, NativeGoldSingleEqualityData.Facts world parent shape machine.inner draw points :=
  data_from_machine parent shape proof 21 world machine rfl output finished
end NativeGoldEqualityDataCases
