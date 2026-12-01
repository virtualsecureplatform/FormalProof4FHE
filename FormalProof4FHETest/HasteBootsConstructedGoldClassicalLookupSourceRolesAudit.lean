module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldRadixConstructionAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.assemble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.assemble

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_blind

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.Oracle.parameters]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.assemble
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec, ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicSources]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_blind
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_sources, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.assemble]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_key
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.assemble]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_key]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_key, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Primitive, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Capacity, `FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"

noncomputable section
namespace LookupSourceRoleCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (pp roots digest)
open NativeGoldRadixCases (input)
open NativeGoldRadixConstructionCases (bound)
private def output (borrow : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) : NativeGoldRadixConstruction.Assembly :=
  let borrows := NativeGoldPbsParameters.publicSources borrow (roots 9)
  ⟨borrows,⟨input.source::(input.digits.val++borrows.val),by change 18 < 2^64; decide +kernel⟩,
    ⟨input.digits.val++borrows.val,by change 17 < 2^64; decide +kernel⟩,NativeGoldRadixConstruction.borrowFrame bound.parent (roots 9)⟩
private theorem computed (borrow : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) :
    NativeGoldRadixConstruction.assemble {input with borrow := borrow} bound (roots 9) = some (output borrow) := rfl
example : ConstructedGoldClassicalLookupSourceRoles.Uniform (output (pp 0)).registry (pp 0) := by
  apply ConstructedGoldClassicalLookupSourceRoles.assemble {input with borrow := pp 0} bound (roots 9) (output (pp 0)) (computed _) (pp 0)
  · intro source member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    rfl
  · rfl
example : ((output (pp 0)).registry.val.length,(output (pp 0)).registry.val.map (fun source => source.parameters.queries.val)) =
    (17,List.replicate 17 544) := by decide +kernel
example : (output (pp 4)).registry.val.map (fun source => source.parameters.queries.val) =
    List.replicate 8 544 ++ List.replicate 9 548 := by decide +kernel
example : ¬ConstructedGoldClassicalLookupSourceRoles.Uniform (output (pp 4)).registry (pp 0) := by
  intro uniform
  have registered : (output (pp 4)).registry.val[8]? = some ⟨pp 4,digest⟩ := rfl
  have different := congrArg (fun p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => p.queries.val)
    (uniform ⟨pp 4,digest⟩ (List.mem_of_getElem? registered))
  change 548 = 544 at different
  omega
end LookupSourceRoleCases

end
