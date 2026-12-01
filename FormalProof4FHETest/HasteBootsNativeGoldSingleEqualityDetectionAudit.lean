module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleEqualityHistoryAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.slice

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.Miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.Miss

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.miss_of_points' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.miss_of_points

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.miss_of_points
    [``FormalProof4FHE.HasteBoots.PackedZeroFirst.polynomial_node,
     ``FormalProof4FHE.HasteBoots.PackedZeroEquality.weighted_sum,
     ``FormalProof4FHE.HasteBoots.PackedEqualityCube.weighted_sum,
     ``FormalProof4FHE.HasteBoots.PackedZeroEquality.mle_degree,
     ``MvPolynomial.MLE_eq_zero_iff]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.begin_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.metadata_schema,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.miss_of_points]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.initialized] do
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

namespace NativeGoldEqualityDetectionCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
open NativeGoldEqualityCases
open NativeFields (Goldilocks)
open NativeFieldRepresentation (goldValue)
open scoped BigOperators
private theorem detection_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted shape,
      ∃ draw points, ∃ facts : NativeGoldSingleEqualityData.Facts world parent shape machine.inner draw points,
        NativeGoldSingleEqualityDetection.Miss shape admitted points facts.count facts.widths := by
  subst machine
  exact NativeGoldSingleEqualityDetection.initialized parent shape proof fuel world output finished
private theorem count : points.length = 2 := by decide +kernel
private theorem widths : ∀ point ∈ points, point.length = 2 := by decide +kernel
private def pointValue (point coordinate : Fin 2) : Goldilocks :=
  goldValue (NativeGoldPackedZeroPublicFactor.pointWords 2 2 points count widths point coordinate)
private theorem pointZero : pointValue 0 = fun coordinate : Fin 2 => if coordinate.val = 0 then 1 else 2 := by decide +kernel
private theorem pointOne : pointValue 1 = fun coordinate : Fin 2 => if coordinate.val = 0 then 3 else 4 := by decide +kernel
private def values (cell : PackedZeroEquality.Cell 2) : Goldilocks := ((cell 0).val : Goldilocks) - ((cell 1).val : Goldilocks) + 1
example : values (fun _ => 0) = 1 := by decide +kernel
example : MvPolynomial.MLE values ≠ 0 := by
  intro zero
  have value := (MvPolynomial.MLE_eq_zero_iff values).mp zero (fun _ => 0)
  norm_num [values] at value
example : (MvPolynomial.MLE values).totalDegree ≤ 2 := PackedZeroEquality.mle_degree values
example : MvPolynomial.eval (pointValue 0) (MvPolynomial.MLE values) = 0 := by
  rw [←PackedZeroEquality.weighted_sum (pointValue 0) values]
  simp_rw [PackedZeroEquality.equality_prod,pointZero]
  decide +kernel
example : MvPolynomial.eval (pointValue 1) (MvPolynomial.MLE values) = 0 := by
  rw [←PackedZeroEquality.weighted_sum (pointValue 1) values]
  simp_rw [PackedZeroEquality.equality_prod,pointOne]
  decide +kernel
example : ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted shape,
    ∃ draw points, ∃ facts : NativeGoldSingleEqualityData.Facts world parent shape machine.inner draw points,
      NativeGoldSingleEqualityDetection.Miss shape admitted points facts.count facts.widths :=
  detection_from_machine parent shape proof 21 world machine rfl output finished
end NativeGoldEqualityDetectionCases
