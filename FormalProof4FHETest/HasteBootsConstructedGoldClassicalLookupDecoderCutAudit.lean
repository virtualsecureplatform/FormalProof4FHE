module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeLookupContextAtFirstAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.scalar_at_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.scalar_at_cut

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.native_query_at_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.native_query_at_cut

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.upgrade

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.scalar_at_cut
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical, ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.native_query_at_cut
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.native_query, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.scalar_at_cut]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts, ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.upgrade
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.scalar_at_cut]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_standard, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.upgrade]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Primitive, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Capacity, `FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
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
namespace LookupDecoderCutCases
open FormalProof4FHE.HasteBoots
open ContextAtResolvedReadCases (world digest root input)
open ClassicalGoldRoleBundle (Bundle parameters)
private def hashing (bundle : Bundle) : OracleProgram.Program Unit :=
  .hash (GoldContextInput.bytes (parameters bundle .coefficients)) (fun _ => .read input 99 1 (fun _ => .pure ()))
private def first (bundle : Bundle) : ProgramFirstStreamRead.First (hashing bundle) world input :=
  ⟨1,99,1,(fun _ => .pure ()),rfl,rfl,rfl,by decide +kernel,rfl⟩
private theorem selected (bundle : Bundle) :
    NativeLookupCommonFirstCut.AtCut (first bundle) (digest,root) (parameters bundle .coefficients) := by
  have registered : ((digest,root),SourceHistoryOwnerLog.selected
      (OracleProgram.runPrefix (first bundle).position (hashing bundle) world).run.2 digest root) ∈
      ProgramSourceReadCut.entries (hashing bundle) (first bundle).position world := by
    rw [ProgramSourceReadCut.first_entries (first bundle)]
    exact List.mem_map.mpr ⟨(digest,root),(ProgramSourceReadCut.direct_sourceKeys _ input).subset ContextAtResolvedReadCases.member,rfl⟩
  refine ⟨registered,?_,?_⟩
  · exact ProgramSourceReadCut.first_logs digest (first bundle)
      ((digest,root),SourceHistoryOwnerLog.selected (OracleProgram.runPrefix (first bundle).position (hashing bundle) world).run.2 digest root) registered
  · apply ContextAtResolvedRead.cached _ world _ ((OracleProgram.prefix_replay (first bundle).position (hashing bundle)).truthful world) digest
    · rw [GoldContextCollision.context_run]; rfl
    · rw [GoldContextCollision.context_run]; exact List.Sublist.refl _
example (bundle : Bundle) :
    ConstructedGoldNativeScalarSource.scalar bundle .coefficients (Or.inl rfl) digest digest root (OracleProgram.run (hashing bundle) world).run.2 =
      ConstructedGoldNativeScalarSource.scalar bundle .coefficients (Or.inl rfl) digest digest root
        (OracleProgram.runPrefix (first bundle).position (hashing bundle) world).run.2 :=
  ConstructedGoldClassicalLookupDecoderCut.scalar_at_cut (first bundle) bundle .coefficients (Or.inl rfl) (digest,root) (selected bundle) digest
private def raw : List NativeGoldExtensionArithmetic.Word := List.replicate 21 (fun _ => 0)
private theorem checked (bundle : Bundle) : NativeScalarQueryShape.check (parameters bundle .coefficients).numVariables.val 4 raw.length = true := by
  rw [(ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1]
  decide +kernel
example (bundle : Bundle) :
    ((NativeGoldScalarQuery.scalarQuery (parameters bundle .coefficients).numVariables.val 4 raw).bind
      (NativeGoldCoefficientsQuery.interpret 4 (parameters bundle .coefficients).numVariables.val)).map
        (fun query => query.evaluate (ConstructedGoldNativeScalarSource.packed bundle .coefficients (Or.inl rfl) digest digest root
          (OracleProgram.run (hashing bundle) world).run.2)) =
      some (PaddedExtension.encode (padding := 1) NativeExtensionFields.goldilocksBasis
        (ExtensionQuery.evaluate _ (ConstructedGoldNativeScalarSource.point _ raw (checked bundle))
          (ConstructedGoldNativeScalarSource.scalar bundle .coefficients (Or.inl rfl) digest digest root
            (OracleProgram.runPrefix (first bundle).position (hashing bundle) world).run.2))) :=
  ConstructedGoldClassicalLookupDecoderCut.native_query_at_cut (first bundle) bundle .coefficients (Or.inl rfl) (digest,root) (selected bundle) digest raw (checked bundle)
example (bundle : Bundle) : NativeScalarQueryShape.check (parameters bundle .coefficients).numVariables.val 4 20 = false := by
  rw [(ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1]
  decide +kernel
example (bundle : Bundle) : ((first bundle).position,(first bundle).offset) = (1,99) := rfl
end LookupDecoderCutCases

end
