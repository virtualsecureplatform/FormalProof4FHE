module
import all FormalProof4FHE.HasteBoots.SourceHistoryReadCut
import all Init.Data.String.Defs
import Lean
import FormalProof4FHE.HasteBoots.NativeTranscriptFraming

/-- info: 'FormalProof4FHE.HasteBoots.SourceHistoryReadCut.selected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.SourceHistoryReadCut.selected_eq

/-- info: 'FormalProof4FHE.HasteBoots.SourceHistoryReadCut.resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.SourceHistoryReadCut.resolved

/-- info: 'FormalProof4FHE.HasteBoots.SourceHistoryReadCut.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.SourceHistoryReadCut.direct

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
  requires ``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.selected_eq
    [``FormalProof4FHE.HasteBoots.StoredSourceSnapshotSelection.run_value,
     ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.key_view,
     ``FormalProof4FHE.HasteBoots.ExecutableSourceHistory.reconstruct_eq,
     ``FormalProof4FHE.HasteBoots.ExecutableSourceSelection.select_eq]
  requires ``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.resolved
    [``FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.selected_history,
     ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.of_snapshot,
     ``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.selected_eq]
  requires ``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.direct
    [``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.resolved]
  for name in [``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.selected_eq,``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.resolved,``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.direct] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "pre-read source association must not assume adaptive uniformity or extension-field sampling"

namespace SourceHistoryReadCutCases
open FormalProof4FHE.HasteBoots
private def context : NativeRootMessage.Digest := fun _ => 1
private def root : NativeRootMessage.Digest := fun _ => 2
private def keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source := ⟨[(context,root),(context,root)],by decide⟩
private def frame : TranscriptFrame.Frame := ⟨1,NativeCanonicalLookupWire.registryLabel,NativeCanonicalLookupWire.sourcesCodec.encode keys⟩
private def parent : NativeTranscript.Transcript := NativeCanonicalLookupWire.registry ⟨[],fun _ => 0⟩ keys
private def input := parent.input
private def before : List NativeTranscript.Observation := [.hash [7] (List.replicate 64 0)]
private def later : List NativeTranscript.Observation := [.hash [8] (List.replicate 64 0)]
private theorem parent_framed : NativeTranscriptFraming.Framed parent := by
  refine ⟨[frame],?_,?_⟩
  · simp only [parent,NativeCanonicalLookupWire.registry_input,TranscriptFrame.encodeMany,List.nil_append,List.append_nil]
    rfl
  · intro candidate member
    obtain rfl := List.mem_singleton.mp member
    unfold TranscriptFrame.Valid
    decide +kernel
example : (NativeParentLedger.direct input).map (fun key => key.2 0) = [2,2] := by decide +kernel
example : (SourceHistoryOwnerLog.selected before context root).length = 1 := by decide +kernel
-- New keys freeze the old hash log before seeing any output value.
example : (SourceHistoryOwnerLog.selected (before ++ .output input 99 [0] :: later) context root).length = 1 := by decide +kernel
example : (SourceHistoryOwnerLog.selected (before ++ .output input 99 [9,10] :: later) context root).length = 1 := by decide +kernel
-- An existing mark survives a second read and a later hash.
example : (SourceHistoryOwnerLog.selected (before ++ [.output input 0 [0]] ++ later ++ [.output input 200 [1]]) context root).length = 1 := by decide +kernel
-- Empty reads do not freeze the source; the next hash remains in its log.
example : (SourceHistoryOwnerLog.selected (before ++ [.output input 0 []] ++ later ++ [.output input 99 [1]]) context root).length = 2 := by decide +kernel
end SourceHistoryReadCutCases
