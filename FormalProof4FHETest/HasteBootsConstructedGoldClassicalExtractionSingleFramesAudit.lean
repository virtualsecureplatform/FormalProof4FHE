module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized_output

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionOrigin.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsProgram.completed_origin,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.accepted_extension]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized_output
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsProgram.completed_origin,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized_output] do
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
              `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed,
              `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends,
              `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain,
              `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain,
              `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.CallFits,
              `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized single framing assumes independent polynomial, geometry, metadata, framing, authentication or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized single framing takes an independent history or source log"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames.initialized_output] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound,
        `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.trace_extension, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes,
        `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked native framing uses an independent proof-size domain, probability theorem or obsolete arithmetic"

noncomputable section

end
