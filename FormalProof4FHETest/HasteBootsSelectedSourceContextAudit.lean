module
import all FormalProof4FHE.HasteBoots.SelectedSourceContext
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsContextAtResolvedReadAudit

/-- info: 'FormalProof4FHE.HasteBoots.SelectedSourceContext.contexts_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.SelectedSourceContext.contexts_log

/-- info: 'FormalProof4FHE.HasteBoots.SelectedSourceContext.resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.SelectedSourceContext.resolved

/-- info: 'FormalProof4FHE.HasteBoots.SelectedSourceContext.cached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.SelectedSourceContext.cached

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
  requires ``FormalProof4FHE.HasteBoots.SelectedSourceContext.contexts_log
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts,``FormalProof4FHE.HasteBoots.OracleProgram.run_bind]
  requires ``FormalProof4FHE.HasteBoots.SelectedSourceContext.resolved
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_entries]
  requires ``FormalProof4FHE.HasteBoots.SelectedSourceContext.cached
    [``FormalProof4FHE.HasteBoots.SelectedSourceContext.resolved,``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached_or_bad]
  for name in [``FormalProof4FHE.HasteBoots.SelectedSourceContext.contexts_log,``FormalProof4FHE.HasteBoots.SelectedSourceContext.resolved,``FormalProof4FHE.HasteBoots.SelectedSourceContext.cached] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "source context association uses unrelated arithmetic or probability assumptions"

noncomputable section
namespace SelectedContextCases
open FormalProof4FHE.HasteBoots
open ContextAtResolvedReadCases (pp world digest root input late first hashed full)
private theorem selected : NativeLookupScalarFirstRead.AtFirst late world input (digest,root) := by
  have resolved := (ProgramSourceReadCut.direct_sourceKeys [] input).subset ContextAtResolvedReadCases.member
  have registered : ((digest,root),SourceHistoryOwnerLog.selected (OracleProgram.runPrefix first.position late world).run.2 digest root) ∈
      ProgramSourceReadCut.entries late first.position world := by
    rw [ProgramSourceReadCut.first_entries first]
    exact List.mem_map.mpr ⟨(digest,root),resolved,rfl⟩
  have owner := ProgramSourceReadCut.first_logs digest first
    ((digest,root),SourceHistoryOwnerLog.selected (OracleProgram.runPrefix first.position late world).run.2 digest root) registered
  exact ⟨first,registered,owner⟩
example : ProgramContextTarget.Bad late world := by
  rcases SelectedSourceContext.cached late world input (digest,root) selected pp hashed full with available | bad
  · obtain ⟨other,_,_,cached⟩ := available
    rw [other.position_unique first] at cached
    change none = some digest at cached
    cases cached
  · exact bad
private def entry : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored := ⟨pp,root⟩
private theorem collected : (OracleProgram.run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row [entry,entry]) world).run.1 =
    some [(digest,root),(digest,root)] := by
  simp only [entry,NativeSharedLookupParent.contexts,OracleProgram.run_bind,ObservationReplay.run_bind,hashed,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,Option.map_some]
example : (OracleProgram.run (NativeBrakedownContext.context NativeGoldBlockCode.description.row pp) world).run.2.Sublist
    (OracleProgram.run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row [entry,entry]) world).run.2 :=
  SelectedSourceContext.contexts_log _ _ world _ collected entry List.mem_cons_self
example : (OracleProgram.run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row [entry,entry]) world).run.2.length = 2 := by decide +kernel
end SelectedContextCases
end
