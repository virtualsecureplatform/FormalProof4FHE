module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleEqualityHistoryAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.All' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.All

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.Traced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.Traced

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.all_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.all_mono

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.tick

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.steps

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.draw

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.All
    [``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.Traced
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.All,
     ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.tick
    [``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.initial,
     ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.drive,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.finish_status,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.after_finished,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.prepare]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.steps
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.tick]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.steps,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.initial]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.draw
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.initialized]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.All,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.Traced,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery.EqualityMiss,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.PrivateHashExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "{name} assumes independent source, draw, geometry, authentication or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized endpoint takes an independent history or source log"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.All,``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.Traced,``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.tick,``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.steps,``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.initialized,``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.draw] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native base-field endpoint uses unrelated uniform-coin soundness or extension-field assembly"

namespace NativeGoldSingleFieldLogsCases
open FormalProof4FHE.HasteBoots
open NativeGoldEqualityCases
-- Both the ordinary run and the run with a rejected first candidate retain
-- the original collector origin for every completed and suspended draw.
example : NativeGoldSingleFieldLogs.Traced world machine
    (NativeGoldSingleZeroVerifier.execute shape proof 21 (NativeGoldSingleZeroVerifier.initial parent shape proof) world).2 :=
  NativeGoldSingleFieldLogs.initialized world parent shape proof 21
example : NativeGoldSingleFieldLogs.Traced rejected rejectedMachine
    (NativeGoldSingleZeroVerifier.execute shape proof 25 (NativeGoldSingleZeroVerifier.initial parent shape proof) rejected).2 :=
  NativeGoldSingleFieldLogs.initialized rejected parent shape proof 25
example : NativeGoldSingleFieldLogs.Traced rejected
    (NativeGoldSingleZeroVerifier.execute shape proof 2 (NativeGoldSingleZeroVerifier.initial parent shape proof) rejected).1
    (NativeGoldSingleZeroVerifier.execute shape proof 2 (NativeGoldSingleZeroVerifier.initial parent shape proof) rejected).2 :=
  NativeGoldSingleFieldLogs.initialized rejected parent shape proof 2
end NativeGoldSingleFieldLogsCases
