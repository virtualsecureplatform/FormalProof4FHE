module
import all FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldExtractionObligationsAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.openings_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.openings_observed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized_call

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.openings_observed
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.run_steps]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace.receipts,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.openings_observed]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized_call
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized,``FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory.initialized_call] do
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

namespace NativeGoldExtractionHistoryCases
open FormalProof4FHE.HasteBoots
open NativeGoldExtractionEventCases
open NativeGoldExtractionHistory
-- Original claim bytes remain raw even when their field projections agree.
private def aliasContext : NativeGoldKeySwitchExtraction.Context :=
  {context 0 with input := {(context 0).input with proof := {(context 0).input.proof with
    extraction := {(context 0).input.proof.extraction with value :=
      ⟨[NativePrimeRequest.goldWord NativeFields.goldilocksModulus,0,0,0],by decide⟩}}}}
example : (NativeGoldExtractionHistory.context aliasContext (work 0)).claimed.val.map NativeFieldRepresentation.goldValue =
    ([0,0,0,0] : List NativeFields.Goldilocks) := by decide +kernel
example : (NativeGoldExtractionHistory.context aliasContext (work 0)).claimed.val[0]?.map Fin.val =
    some NativeFields.goldilocksModulus := by decide +kernel
-- A terminal root does not select or rebuild the allocated parameter object.
private def differentRoot : NativeGoldKeySwitchExtraction.Work :=
  {work 0 with terminal := {(work 0).terminal with source := {(work 0).terminal.source with root := fun _ => 1}}}
example : (NativeGoldExtractionHistory.context (context 0) differentRoot).root 0 = 1 ∧
    (NativeGoldExtractionHistory.context (context 0) differentRoot).parameters = (context 0).input.parameters 0 := ⟨rfl,rfl⟩
end NativeGoldExtractionHistoryCases
