module
import all FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldExtractionCellsAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.ofFlat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.ofFlat

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.flat_ofFlat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.flat_ofFlat

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.increment

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.candidate_increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.candidate_increment

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.ofFlat
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.address,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.address_bound]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.increment
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.ofFlat,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coordinates]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.candidate_increment
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.flat_ofFlat,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coordinates]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.initialized_size,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.candidate_increment]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldMatrixWeights.QueryValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.HasSource,
              `FormalProof4FHE.HasteBoots.SharedOpeningAvailability.SingleView,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized extraction source assumes an independent source, framing, code, geometry, draw, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "deterministic source recovery must not assume independent uniform adaptive transcript coins"

namespace NativeGoldExtractionCandidateCipherCases
open FormalProof4FHE.HasteBoots
open NativeGoldExtractionEventCases
open NativeGoldExtractionCandidateCipher
private theorem packing : 2^(work 0).claim.query.length*((context 0).input.parameters 0).width.val =
    2*(context 0).input.key.config.n.val := by decide
private def recovered := increment (context 0) (work 0) packing (candidate 0)
-- Both cipher halves and their boundary cells retain native scalar addresses.
example : List.ofFn (recovered false) = ((List.range 16).map Nat.cast : List NativeFields.Goldilocks) := by decide +kernel
example : List.ofFn (recovered true) = ((List.range 16).map (fun i => (16+i : ℕ)) : List NativeFields.Goldilocks) := by decide +kernel
example : NativeGoldExtractionCells.candidate (context 0) (work 0) packing recovered = candidate 0 :=
  candidate_increment (context 0) (work 0) packing (candidate 0)
-- A cell outside the checked output prefix still belongs to the same source.
private def changed (_ : MatrixFold.Cube 3) (lane : Fin 4) : NativeFields.Goldilocks := if lane.val = 3 then 99 else 0
example : increment (context 0) (work 0) packing changed true ⟨15,by decide⟩ = 99 := by decide +kernel
example : increment (context 0) (work 0) packing changed false ⟨0,by decide⟩ = 0 := by decide +kernel
example : NativeGoldKeySwitchOutputReduction.flat 1 (ofFlat 1 (fun i => if i.val = 0 then 7 else 11)) ⟨0,by decide⟩ = 7 ∧
    NativeGoldKeySwitchOutputReduction.flat 1 (ofFlat 1 (fun i => if i.val = 0 then 7 else 11)) ⟨1,by decide⟩ = 11 := by decide +kernel
end NativeGoldExtractionCandidateCipherCases
