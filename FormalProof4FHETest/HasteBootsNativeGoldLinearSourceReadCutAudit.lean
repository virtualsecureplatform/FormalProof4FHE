module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut
import Lean

import all FormalProof4FHE.HasteBoots.StoredSourceMentionsCost
import all Init.Data.String.Defs

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.frames' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.frames

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.direct

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.extended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.extended

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.prime_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.prime_pending

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.first_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.first_entries

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.owner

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.frames
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.append, ``FormalProof4FHE.HasteBoots.TranscriptFrame.encodeMany]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.direct
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearRootView.complete, ``FormalProof4FHE.HasteBoots.NativeRootInputView.recognized_sources, ``FormalProof4FHE.HasteBoots.NativeRootInputView.raw_complete]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.extended
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.direct, ``FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.direct, ``FormalProof4FHE.HasteBoots.NativeTranscriptFraming.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.prime_pending
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.extended, ``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_prepare, ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.beginField]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.first_entries
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_entries, ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.direct_sourceKeys, ``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.extended]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.owner
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.resolved, ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys_eq_native, ``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.extended]

namespace LinearSourceCases
open FormalProof4FHE.HasteBoots
private def context : NativeRootMessage.Digest := fun _ => 1
private def root : NativeRootMessage.Digest := fun _ => 2
private def keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source :=
  ⟨[(context,root),(context,root)],by decide⟩
private def relations : NativeGoldLinearWire.Relations :=
  ⟨[⟨[(0,1),(1,0),(0,1)],by decide⟩],by decide⟩
private def frame : TranscriptFrame.Frame :=
  ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload keys relations⟩
private def input := TranscriptFrame.encode frame
private def world : InputIndexedOracle.World := fun _ => 0
private def program : OracleProgram.Program Unit :=
  .hash [7] (fun _ => .read input 99 1 (fun _ => .hash [8] (fun _ => .read input 0 8 (fun _ => .pure ()))))
private def first : ProgramFirstStreamRead.First program world input :=
  ⟨1,99,1,(fun _ => .hash [8] (fun _ => .read input 0 8 (fun _ => .pure ()))),rfl,rfl,rfl,by decide,rfl⟩
-- Duplicate slots are retained at the earlier partial prequery.
example : (ProgramSourceReadCut.entries program 1 world).map (fun entry => entry.1.2 0) = [2,2] := by decide +kernel
example : (ProgramSourceReadCut.entries program 1 world).map (fun entry => entry.2.length) = [1,1] := by decide +kernel
example : ∀ entry ∈ ProgramSourceReadCut.entries program first.position world,
    SourceHistoryOwnerLog.selected (OracleProgram.run program world).run.2 entry.1.1 entry.1.2 = entry.2 :=
  ProgramSourceReadCut.first_logs (fun _ => 0) first
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
example : SourceHistoryOwnerLog.selected (OracleProgram.run program world).run.2 context root =
    SourceHistoryOwnerLog.selected (OracleProgram.runPrefix first.position program world).run.2 context root := by
  exact NativeGoldLinearSourceReadCut.owner (fun _ => 0) parent
    (NativeGoldLinearWire.append parent keys relations) keys relations
    (NativeTranscriptFraming.empty _) (by unfold TranscriptFrame.Valid; decide +kernel)
    (NativeTranscriptExtension.Extends.refl _) first (context,root) List.mem_cons_self
-- No suffix may be ignored, even when the ordered source vector is valid.
example : NativeRootInputView.frameSources {frame with message := frame.message ++ [0]} = none := by decide +kernel
example : NativeRootInputView.frameSources {frame with message := NativeCanonicalLookupWire.sourcesCodec.encode keys} = none := by decide +kernel
-- Raw zero terms and repeated addresses survive the measured complete decoder.
example : ((StoredLinearMessageCost.decode frame.message).value.map (fun data =>
    data.relations.val.map (fun relation => relation.val.map (fun term => (term.1.val,term.2.val))))) =
      some [[(0,1),(1,0),(0,1)]] := by decide +kernel
example : ((StoredSourceMentionsCost.frameSources frame).value.getD []).map
    (fun key => key.2.get 0) = [2,2] := by decide +kernel
example : (StoredSourceMentionsCost.frameSources {frame with kind := 0}).value = none := by decide +kernel
end LinearSourceCases
