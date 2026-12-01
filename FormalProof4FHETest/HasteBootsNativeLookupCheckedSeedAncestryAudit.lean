module
import all FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.seedInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.seedInput

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol_in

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
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.seedInput
    [``FormalProof4FHE.HasteBoots.NativeForkAncestry.seedInput,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupChild.prepare,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.prepare]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.bound_origin,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupChild.launch_spec,
     ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.packet_domain,
     ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.domain,
     ``FormalProof4FHE.HasteBoots.NativeLookupParentFraming.preflight,
     ``FormalProof4FHE.HasteBoots.NativeRegistryAncestry.bound_registered_sources,
     ``FormalProof4FHE.HasteBoots.NativeRegistryAncestry.contexts_order,
     ``FormalProof4FHE.HasteBoots.NativeCanonicalMessageBounds.sources_length]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol_in
    [``FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol,
     ``FormalProof4FHE.HasteBoots.SeedAncestryEmbedding.realized_sublist]
  for name in [``FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.seedInput,``FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol,``FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol_in] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.ScalarProofFraming.roundDomain_of_bytes, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "first-read source selection uses independent proof bytes, probability claims or obsolete arithmetic"

noncomputable section
namespace CheckedSeedAncestryCases
open FormalProof4FHE.HasteBoots
open HasteBootsSmoke.SharedBodyExecutionSmoke (description registry helper parent requests proof world completed accepted_bound)
private def native := NativeSharedLookupExecution.protocol description registry helper parent requests proof 30 30 30
private theorem framed : NativeTranscriptFraming.Framed parent :=
  (NativeTranscriptFraming.framed_iff_decode parent).mpr (by decide +kernel)
private theorem small : NativeLookupCheckedMessageBounds.Small requests := by
  refine ⟨by change 1 ≤ 2^21; decide +kernel,?_⟩
  intro request member
  cases List.mem_singleton.mp member
  refine ⟨by change 1 ≤ 2^21; decide +kernel,?_,by change 1 ≤ 4; decide +kernel⟩
  intro row member
  cases List.mem_singleton.mp member
  change 1 ≤ 4
  decide +kernel
example : ∃ result, completed.1 = some (.bound result) ∧ ∃ sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source,
    (OracleProgram.run (NativeSharedLookupParent.contexts description registry.val) world).run.1 = some sources.val ∧
    ∀ key ∈ sources.val, ∃ index, NativeSeedAncestry.Realized world completed.2
      (NativeLookupCheckedSeedAncestry.seedInput description registry helper parent requests proof world) index (.source key) := by
  obtain ⟨result,success⟩ := accepted_bound
  obtain ⟨sources,contexts,_,realized⟩ := NativeLookupCheckedSeedAncestry.protocol description registry helper parent requests proof 30 30 30
    world result success framed small (by change 1 ≤ 2^21; decide +kernel)
  exact ⟨result,success,sources,contexts,realized⟩
private def outer := OracleProgram.Program.start [31] native
private theorem prepend_log {A : Type} (next : OracleProgram.Program A) (reference : InputIndexedOracle.World) :
    (OracleProgram.run next reference).run.2.Sublist (OracleProgram.run (.start [31] next) reference).run.2 := by
  change (OracleProgram.run next reference).run.2.Sublist
    ([NativeTranscript.Observation.start [31]] ++ (OracleProgram.run next reference).run.2)
  exact List.sublist_append_right _ _
private theorem observed : (OracleProgram.run native world).run.2.Sublist (OracleProgram.run outer world).run.2 := by
  unfold outer
  exact prepend_log native world
example : ∃ result, completed.1 = some (.bound result) ∧ ∃ sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source,
    (OracleProgram.run (NativeSharedLookupParent.contexts description registry.val) world).run.1 = some sources.val ∧
    ∀ key ∈ sources.val, ∃ index, NativeSeedAncestry.Realized world (OracleProgram.run outer world).run.2
      (NativeLookupCheckedSeedAncestry.seedInput description registry helper parent requests proof world) index (.source key) := by
  obtain ⟨result,success⟩ := accepted_bound
  obtain ⟨sources,contexts,_,realized⟩ := NativeLookupCheckedSeedAncestry.protocol_in outer description registry helper parent requests proof 30 30 30
    world result success observed framed small (by change 1 ≤ 2^21; decide +kernel)
  exact ⟨result,success,sources,contexts,realized⟩
end CheckedSeedAncestryCases

end
