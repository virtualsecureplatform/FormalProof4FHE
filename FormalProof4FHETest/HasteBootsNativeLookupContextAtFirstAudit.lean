module
import all FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsContextAtResolvedReadAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.CachedAtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.CachedAtFirst

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.upgrade

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.completed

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
  requires ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad
    [``FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, ``FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.CachedAtFirst
    [``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.entries, ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected, ``FormalProof4FHE.HasteBoots.JointHashCache.project, ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts, ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context, ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.CachedAtFirst]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.upgrade
    [``FormalProof4FHE.HasteBoots.NativeRegistryAncestry.contexts_slot, ``FormalProof4FHE.HasteBoots.SelectedSourceContext.contexts_log, ``FormalProof4FHE.HasteBoots.SelectedSourceContext.cached]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.completed
    [``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.completed, ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_batches_origin, ``FormalProof4FHE.HasteBoots.NativeRegisteredLookup.helpers_erasure, ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.helpers_origin, ``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.protocol, ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_helpers, ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.upgrade]

noncomputable section
namespace ContextAtFirstCases
open FormalProof4FHE.HasteBoots
open ContextAtResolvedReadCases (pp world digest root input early late)
private def first : ProgramFirstStreamRead.First early world input :=
  ⟨1,99,1,(fun _ => .pure ()),rfl,rfl,rfl,by decide +kernel,rfl⟩
private theorem registered : ((digest,root),SourceHistoryOwnerLog.selected (OracleProgram.runPrefix first.position early world).run.2 digest root) ∈
    ProgramSourceReadCut.entries early first.position world := by
  rw [ProgramSourceReadCut.first_entries first]
  exact List.mem_map.mpr ⟨(digest,root),(ProgramSourceReadCut.direct_sourceKeys _ input).subset ContextAtResolvedReadCases.member,rfl⟩
example : NativeLookupContextAtFirst.CachedAtFirst early world input (digest,root) pp := by
  refine ⟨first,registered,?_,?_⟩
  · exact ProgramSourceReadCut.first_logs digest first
      ((digest,root),SourceHistoryOwnerLog.selected (OracleProgram.runPrefix first.position early world).run.2 digest root) registered
  · decide +kernel
example : NativeLookupContextAtFirst.Bad late world := by
  right
  have resolved := (ProgramSourceReadCut.direct_sourceKeys [] input).subset ContextAtResolvedReadCases.member
  rcases ContextAtResolvedRead.cached_or_bad late world input ContextAtResolvedReadCases.first pp (digest,root)
      ContextAtResolvedReadCases.hashed ContextAtResolvedReadCases.full resolved with impossible | bad
  · cases impossible
  · exact bad
example : (first.position,first.offset) = (1,99) := rfl
end ContextAtFirstCases

end
