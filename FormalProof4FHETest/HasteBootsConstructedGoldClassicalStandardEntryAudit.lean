module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchBindingAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.switching' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.switching

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.Context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.Context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.retained

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.initialized_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.initialized_full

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.switching
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.SwitchingConfig.mk,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.SwitchingKey.mk]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.switching,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.Context.mk,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.Context.mk,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.Context.mk,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.Context.mk,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.Context.mk]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.program
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.initialized_full
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames.initialized_full]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.initialized_full] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeChildParentFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "final lookup framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.initialized_full] do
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
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.initialized_full] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "final lookup framing uses probability assumptions, independent proof domains or obsolete arithmetic"
  let constructor ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.Context.mk
  liftTermElabM do
    forallTelescope constructor.type fun arguments _ => do
      for argument in arguments do
        let counts := constants (← argument.fvarId!.getDecl).type
        for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.SwitchingKey, `FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.SwitchingConfig, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
          unless counts.getD forbidden 0 = 0 do
            throwError "standard entry takes a replacement configuration or an independent certificate"
  let entry := constants (← body ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.program)
  for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.appendBytes, `FormalProof4FHE.HasteBoots.NativeTranscript.new, `FormalProof4FHE.HasteBoots.NativeTranscript.fingerprint] do
    unless entry.getD forbidden 0 = 0 do
      throwError "standard entry must execute the original program without extra transcript operations"

noncomputable section
namespace StandardEntryCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (digest roots parent world setup)
open NativeGoldKeySwitchCases (input)
open ConstructedGoldClassicalStandardEntry (switching)
private def key := switching digest (roots 13) 1
example : (key.config.n.val,key.config.lwe.val,key.config.bits.val,key.config.repetitions.val) = (1024,728,5,1) := by decide +kernel
example : (NativeGoldKeySwitchWire.decomposition key.config).map
    (fun actual => (actual.bits.val,actual.logicalLength.val,actual.repetitions.val)) = some (5,2048,1) := by decide +kernel
example : (NativeGoldKeySwitchWire.digits key.config).map Fin.val = some 13 := by decide +kernel
private def aliasRoots : NativePrefixCodec.Vector NativeRootMessage.Digest :=
  ⟨[fun _ => 3,fun _ => 9,fun _ => 3],by decide⟩
example : ((switching digest aliasRoots 7).roots.val.map (fun root => root 0),
    (switching digest aliasRoots 7).config.repetitions.val) = ([3,9,3],7) := by decide +kernel
example : (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent {input with key := key}) world).run.1.isSome = true := by decide +kernel
example : (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent
    {input with key := switching (fun _ => 1) (roots 13) 1}) world).run.1.isNone = true := by decide +kernel
example : (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent
    {input with key := switching digest (roots 12) 1}) world).run.1.isNone = true ∧
    (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent
      {input with key := switching digest (roots 12) 1}) world).run.2.length = 5 := by decide +kernel
example : (ConstructedGoldPbsHadamardEntry.setup 1 1 setup.br {key with config := {key.config with bits := 8}}).ks.config.bits.val = 8 := by decide +kernel
end StandardEntryCases
end
