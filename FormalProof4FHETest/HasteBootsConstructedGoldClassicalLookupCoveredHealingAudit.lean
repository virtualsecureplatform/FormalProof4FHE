module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.RadixModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.RadixModels

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.upgrade

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.RadixModels
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupHealing.RadixModels, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.Consequences, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.lookupContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.upgrade
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.consequences]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupHealing.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.upgrade]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.SourceCovered, `FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.Covered, `FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.Consequences, `FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.HelperCovered, `FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.Wrong, `FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.Consequences, `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds, `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader, `FormalProof4FHE.HasteBoots.NativeScalarBatchHistory.Chain, `FormalProof4FHE.HasteBoots.ScalarCompletedOrigin.Produced, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Models, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Stable, `FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperAt, `FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.Valid, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted, `FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.Receipt, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"
        let counts := constants conclusion
        unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst.Bad 0 == 1 do
          throwError "all original lookups must share the whole-program ordering exception"

namespace FormalProof4FHE.HasteBoots.InitializedCoveredHealingCases
open ClassicalGoldRoleBundle (Bundle parameters)
noncomputable section
-- Adding coverage consequences retains the full original helper parameters,
-- including when no checked job can instantiate a consequence.
example {A Memory : Type} (bundle : Bundle) (program : OracleProgram.Program A)
    (ctx : NativeGoldRadixProgram.Context) (world : InputIndexedOracle.World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (changed : (NativeGoldRadixProgram.lookupContext ctx reached).helper.queries.val = 0) :
    after.prepared.body.terminal.checked = [] →
      ¬ ConstructedGoldClassicalLookupCoveredHealing.RadixModels bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl)
        program ctx world reached after := by
  intro _ models
  have original := models.1.1.1.2.1.2.1
  have same := congrArg (fun pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => pp.queries.val) original
  have admitted := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).2.2.2
  omega
end
end FormalProof4FHE.HasteBoots.InitializedCoveredHealingCases
