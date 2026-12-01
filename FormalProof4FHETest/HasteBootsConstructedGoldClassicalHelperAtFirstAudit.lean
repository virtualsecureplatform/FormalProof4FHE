module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.logical_at_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.logical_at_cut

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.decoder_upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.decoder_upgrade

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_blind

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.logical_at_cut
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters, ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.decoder_upgrade
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.logical_at_cut]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_blind
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.decoder_upgrade, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames.initialized_full, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop_trace, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec, ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.radix, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_key
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.decoder_upgrade, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames.initialized_product, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames.original_config, ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.radix, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_key]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_blind,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"
        let counts := constants conclusion
        unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad 0 == 1 do
          throwError "all original lookups must share the whole-program ordering exception"

noncomputable section
namespace ConstructedHelperCutCases
open FormalProof4FHE.HasteBoots
open ClassicalGoldRoleBundle (Bundle Stage parameters)
/-- Helper test packing remains three while native code symbols remain four. -/
example (bundle : Bundle) (stage : Stage) (helper : stage = .helper ∨ stage = .finalHelper) :
    (parameters bundle stage).width.val = 3 ∧ (parameters bundle stage).code.blockWidth.val = 4 := by
  rcases helper with rfl | rfl <;>
    exact ⟨(ClassicalGoldRoleBundle.stage_geometry bundle _).2.1,ConstructedGoldRoleSourceDescriptors.block_width bundle _⟩
/-- Equal-looking hash outputs do not permit replacing the original query quota. -/
example {A : Type} (program : OracleProgram.Program A) (world : InputIndexedOracle.World) (bundle : Bundle)
    (roots : List NativeRootMessage.Digest) (result : NativeSharedLookupBody.Bound) :
    ¬ConstructedGoldClassicalHelperAtFirst.DecoderCuts program world
      {parameters bundle .helper with queries := 0} roots result bundle .helper := by
  rintro ⟨same,_⟩
  have admitted := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).2.2.2
  have equal := congrArg (fun pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => pp.queries.val) same
  change 0 = (parameters bundle .helper).queries.val at equal
  omega
end ConstructedHelperCutCases
end
