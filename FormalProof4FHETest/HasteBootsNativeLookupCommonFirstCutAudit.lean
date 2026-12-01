module
import all FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut
import all FormalProof4FHETest.HasteBootsNativeLookupContextAtFirstAudit
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.at_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.at_cut

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.registry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.registry

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.table_at_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.table_at_cut

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.parameters_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.parameters_unique

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.entries, ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected, ``FormalProof4FHE.HasteBoots.JointHashCache.project, ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.at_cut
    [``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First.position_unique]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.registry
    [``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.at_cut]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.table_at_cut
    [``FormalProof4FHE.HasteBoots.GoldHistorySourceTable.table, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.parameters_unique
    [``FormalProof4FHE.HasteBoots.NativeRootFamilyAudit.cache_mono, ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes_injective, ``FormalProof4FHE.HasteBoots.NativeGoldBatchFamilyAvailability.reconstructed_hash, ``FormalProof4FHE.HasteBoots.OracleProgram.run_replay]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalContextAtFirst.initialized_standard, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.registry]
  for name in [``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Primitive, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Capacity, `FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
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
namespace CommonFirstCutCases
open FormalProof4FHE.HasteBoots
open ContextAtResolvedReadCases (pp world digest root input early)
private def first := ContextAtFirstCases.first
private theorem cached : NativeLookupContextAtFirst.CachedAtFirst early world input (digest,root) pp := by
  refine ⟨first,ContextAtFirstCases.registered,?_,?_⟩
  · exact ProgramSourceReadCut.first_logs digest first
      ((digest,root),SourceHistoryOwnerLog.selected (OracleProgram.runPrefix first.position early world).run.2 digest root)
      ContextAtFirstCases.registered
  · decide +kernel
example : NativeLookupCommonFirstCut.AtCut first (digest,root) pp :=
  NativeLookupCommonFirstCut.at_cut first (digest,root) pp cached
example : pp = pp ∨ NativeRootFamilyLifetime.Bad digest (OracleProgram.run early world).run.2 :=
  NativeLookupCommonFirstCut.parameters_unique first (digest,root) pp pp
    (NativeLookupCommonFirstCut.at_cut first (digest,root) pp cached) (by decide +kernel) digest

private def candidate : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored := {pp with queries := 0}
private def collided : OracleProgram.Program Unit :=
  .hash (GoldContextInput.bytes pp) (fun _ => .hash (GoldContextInput.bytes candidate)
    (fun _ => .read input 99 1 (fun _ => .pure ())))
private def collisionFirst : ProgramFirstStreamRead.First collided world input :=
  ⟨2,99,1,(fun _ => .pure ()),rfl,rfl,rfl,by decide +kernel,rfl⟩
private theorem selected : NativeLookupCommonFirstCut.AtCut collisionFirst (digest,root) pp := by
  have registered : ((digest,root),SourceHistoryOwnerLog.selected
      (OracleProgram.runPrefix collisionFirst.position collided world).run.2 digest root) ∈
      ProgramSourceReadCut.entries collided collisionFirst.position world := by
    rw [ProgramSourceReadCut.first_entries collisionFirst]
    exact List.mem_map.mpr ⟨(digest,root),(ProgramSourceReadCut.direct_sourceKeys _ input).subset ContextAtResolvedReadCases.member,rfl⟩
  refine ⟨registered,?_,?_⟩
  · exact ProgramSourceReadCut.first_logs digest collisionFirst
      ((digest,root),SourceHistoryOwnerLog.selected (OracleProgram.runPrefix collisionFirst.position collided world).run.2 digest root) registered
  · decide +kernel
example : NativeRootFamilyLifetime.Bad digest (OracleProgram.run collided world).run.2 := by
  rcases NativeLookupCommonFirstCut.parameters_unique collisionFirst (digest,root) pp candidate selected (by decide +kernel) digest with same | bad
  · have impossible := congrArg (fun p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => p.queries.val) same
    change 555 = 0 at impossible
    cases impossible
  · exact bad
example : (collisionFirst.position,collisionFirst.offset) = (2,99) := rfl
end CommonFirstCutCases

end
