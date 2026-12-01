module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchProgramAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.Packet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.Packet

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterRadix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterRadix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterPrefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_afterRadix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_afterRadix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_afterPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_afterPrefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.program
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterPrefix]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterPrefix
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterRadix]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterRadix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.extractionContext]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_afterPrefix
    [``FormalProof4FHE.HasteBoots.NativeProgramComposition.bind_assoc,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_afterRadix]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_program
    [``FormalProof4FHE.HasteBoots.NativeProgramComposition.bind_assoc,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_afterPrefix]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.HasSource,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.Frozen,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "{name} assumes forbidden certificate {forbidden}"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized prefix source takes an independent history or source log"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterRadix,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.afterPrefix,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.program,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_afterPrefix,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.resume_program,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut.initialized] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "prefix replay and measurability must not assume independent uniform adaptive transcript coins"

namespace NativeGoldKeySwitchCutCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchPrefixCases (single batch)
open NativeGoldKeySwitchProgramCases (ctx)
-- The actual cut preserves a suspended public-input stage and its exact log.
example : (match (OracleProgram.run (NativeGoldKeySwitchCut.program ctx single batch ()) world).run.1 with
    | .inr (.front (.input _ _ (.sampling _ _))) => true
    | _ => false) = true := by decide +kernel
example : (OracleProgram.run (OracleProgram.bind (NativeGoldKeySwitchCut.program ctx single batch ())
    (NativeGoldKeySwitchCut.resume ctx single)) world).run.2.length = 15 := by decide +kernel
private def missing : NativeGoldKeySwitchProgram.Context :=
  {ctx with front := {ctx.front with input := {ctx.front.input with proof := {ctx.front.input.proof with ntt := ⟨[],by decide⟩}}}}
example : (match (OracleProgram.run (NativeGoldKeySwitchCut.program missing single batch ()) world).run.1 with
    | .inr (.front (.countsRejected _)) => true
    | _ => false) = true := by decide +kernel
-- Original extraction claim bytes are not read at this earlier suspended cut.
private def changed : NativeGoldKeySwitchProgram.Context :=
  {ctx with front := {ctx.front with input := {ctx.front.input with proof := {ctx.front.input.proof with
    extraction := {ctx.front.input.proof.extraction with value := ⟨[],by decide⟩}}}}}
example : (OracleProgram.run (NativeGoldKeySwitchCut.program changed single batch ()) world).run.2 =
    (OracleProgram.run (NativeGoldKeySwitchCut.program ctx single batch ()) world).run.2 := by decide +kernel
-- Changing an unobserved oracle coordinate preserves this actual prefix packet.
example : (OracleProgram.run (NativeGoldKeySwitchCut.program ctx single batch ())
    (Function.update world (.inr ([],0)) 1)).run =
    (OracleProgram.run (NativeGoldKeySwitchCut.program ctx single batch ()) world).run := by
  apply ObservationReplay.update_unobserved (OracleProgram.run_replay _)
  decide +kernel
end NativeGoldKeySwitchCutCases
