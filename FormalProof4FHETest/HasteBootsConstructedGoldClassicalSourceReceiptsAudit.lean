module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsClaimReceiptCoverageSmoke
import all FormalProof4FHETest.HasteBootsNativeGoldRadixProgramAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.AllocatedSources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.AllocatedSources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.allocated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.allocated

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_blind

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.AllocatedSources
    [``FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation.Associated, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters, ``FormalProof4FHE.HasteBoots.NativeSharedSourceClaims.used]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.allocated
    [``FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation.Associated, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_blind
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop_trace, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts, ``FormalProof4FHE.HasteBoots.NativeGoldRadixSourceReceipts.completed, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.allocated]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_key
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_observations, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_key, ``FormalProof4FHE.HasteBoots.NativeGoldRadixSourceReceipts.completed, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.allocated]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_key]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_key, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.AllocatedSources, `FormalProof4FHE.HasteBoots.NativeGoldRadixSourceReceipts.Sources, `FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation.Associated, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Primitive, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Capacity, `FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"
        let counts := constants conclusion
        unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad 0 == 1 do
          throwError "all original lookups must share one whole-program hash event"

noncomputable section
namespace InitializedSourceReceiptCases
open FormalProof4FHE.HasteBoots
open HasteBootsDeferredAvailabilitySmoke (native registry)
open ClaimReceiptCoverageSmoke (after receipt)
private def ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening) :=
  ⟨native.tables,registry,native.parameters,native.parent,⟨[],by decide⟩,NativeGoldRadixProgramCases.lookupProof,0,0,0,native.fieldFuel,6⟩
/-- The later alias inserts every claim; the first original slot owns its batch. -/
example : HasteBootsDeferredAvailabilitySmoke.ctx.state.claims.val.map (fun claim => claim.slot.val) = [1,1,1,1] ∧
    after.receipts.length = 1 ∧ receipt.call.slot = 0 := by decide +kernel
example : receipt.work.binding.queries.val.zip receipt.work.binding.values.val =
    HasteBootsDeferredAvailabilitySmoke.ctx.state.claims.val.map (fun claim => (claim.query,claim.values)) := by decide +kernel
/-- Equal context/root keys do not certify equal complete parameter records. -/
example (lookup : NativeGoldLookupVerification.Prepared Unit) :
    ¬LookupSourceParameterAssociation.Associated ctx lookup after ⟨1,by decide⟩ receipt := by
  intro associated
  have impossible := congrArg (fun pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => pp.queries.val) associated.2.1
  have owner : receipt.call.oracle.parameters.queries.val = 1 := by decide +kernel
  have aliasQuota : (ctx.registry.val.get ⟨1,by decide⟩).parameters.queries.val = 99 := by decide +kernel
  omega
private def wrongRoot : NativeRootMessage.Digest := fun i =>
  if i.val = 0 then (if native.root i = 0 then 1 else 0) else native.root i
private def wrongReceipt : NativeDeferredBatchVerification.Receipt Unit :=
  { receipt with call := { receipt.call with oracle := { receipt.call.oracle with root := wrongRoot } } }
/-- Changing the root cannot turn an accepted owner into an original source receipt. -/
example (lookup : NativeGoldLookupVerification.Prepared Unit) :
    ¬LookupSourceParameterAssociation.Associated ctx lookup after ⟨0,by decide⟩ wrongReceipt := by
  intro associated
  have different : wrongRoot ≠ native.root := by decide +kernel
  exact different associated.2.2.1
end InitializedSourceReceiptCases

end
