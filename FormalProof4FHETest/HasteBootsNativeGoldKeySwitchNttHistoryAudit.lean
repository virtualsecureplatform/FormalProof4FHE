module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.observations

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.ntt_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.ntt_observed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.observations
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program_origin]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.ntt_observed
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.observations]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.privateCounts_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttCounts_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Trace.done_calls,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Trace.receipts]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchAnySourceRisk.Accepted,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.HasSource,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "{name} assumes forbidden certificate {forbidden}"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized early source takes an independent history or source log"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "early source ordering must not assume independent uniform adaptive transcript coins"

namespace NativeGoldKeySwitchNttHistoryCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchCases
private def marked : NativeGoldKeySwitchWire.Input :=
  {input with proof := {proof with ntt := ⟨(List.range 14).map (fun i =>
    {NativeGoldMonomialCases.ntt with coefficients := ⟨[⟨[NativePrimeRequest.goldWord (i+1)],by change 1 < 2^64; decide⟩],by change 1 < 2^64; decide⟩}),
      by simp only [List.length_map,List.length_range]; decide⟩}}
private def marks (input : NativeGoldKeySwitchWire.Input) :=
  (NativeGoldKeySwitchWire.nttItems input).map (fun item => item.2.coefficients.val.map (fun row => row.val.map Fin.val))
-- Aliased roots retain all fourteen original slots and their distinct proofs.
example : (NativeGoldKeySwitchWire.nttItems marked).map (fun item => item.1.1.root 0) = List.replicate 14 0 := by decide +kernel
example : (marks marked)[0]? = some [[1]] ∧ (marks marked)[13]? = some [[14]] := by decide +kernel
example : ((NativeGoldKeySwitchWire.nttItems marked).zipIdx.map Prod.snd) = List.range 14 := by decide +kernel
-- The final coefficient and evaluation objects keep different full parameters.
example : (NativeGoldKeySwitchWire.nttItems marked)[13]?.map (fun item =>
    (item.1.1.parameters.queries.val,item.1.2.parameters.queries.val)) = some (555,556) := by decide +kernel
-- A missing evaluation slot cannot be repaired by finding the same root earlier.
example : (NativeGoldKeySwitchWire.nttItems {marked with proof := {marked.proof with
    evaluations := ⟨marked.proof.evaluations.val.take 13,by decide⟩}})[13]?.isNone = true := by decide +kernel
end NativeGoldKeySwitchNttHistoryCases
