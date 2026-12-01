module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.sources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized_full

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.sources
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build_parameters,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_shape,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.sources,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorTranscriptExtension.program,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptFraming.of_extension]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized_full
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames.initialized_full,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.sources,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized_full] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "accumulator/monomial framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.sources,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized_full] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.CallFits, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid, `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed, `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized batch framing assumes polynomial, geometry, framing, authentication or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized batch framing assumes an independent history or source log"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.sources,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames.initialized_full] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "framing uses probability assumptions, independent proof domains or obsolete arithmetic"
