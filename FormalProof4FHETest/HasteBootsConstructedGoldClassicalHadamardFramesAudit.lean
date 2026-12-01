module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized_ntt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized_ntt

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry.original_input,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.retained_sources,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry.initialized,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_width,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.entry_arity,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized_ntt
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttFullExtension.initialized]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized_ntt] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "single ZeroCheck/relation framing assumes independent serialized-proof domains"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized_ntt,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.Small, `Polynomial, `MvPolynomial, `IsPrimitiveRoot, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.CallFits, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid, `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed, `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized batch framing assumes polynomial, geometry, framing, authentication or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized batch framing assumes an independent history or source log"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames.initialized_ntt] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single framing uses probability assumptions, batch execution, independent proof domains or obsolete arithmetic"
