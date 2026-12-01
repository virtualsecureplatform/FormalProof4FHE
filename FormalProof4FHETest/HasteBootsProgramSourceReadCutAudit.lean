module
import all FormalProof4FHE.HasteBoots.ProgramSourceReadCut
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsSourceHistoryReadCutAudit

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys_eq_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys_eq_native

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.direct_sourceKeys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.direct_sourceKeys

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.view

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.entries

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.replay

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.update_unobserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.update_unobserved

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.event_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.event_measurable

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_entries

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.resolved

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_logs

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
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys
    [``FormalProof4FHE.HasteBoots.NativeParentHistory.record,
     ``FormalProof4FHE.HasteBoots.NativeParentLedger.resolve]
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys_eq_native
    [``FormalProof4FHE.HasteBoots.NativeRootFamilyState.fold_parent]
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.view
    [``FormalProof4FHE.HasteBoots.OracleProgram.nextRequest,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys,
     ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected]
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.entries
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.view,
     ``FormalProof4FHE.HasteBoots.OracleProgram.runPrefix]
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.replay
    [``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay]
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.update_unobserved
    [``FormalProof4FHE.HasteBoots.OracleProgram.prefix_update_unobserved]
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.event_measurable
    [``FormalProof4FHE.HasteBoots.OracleProgramHistory.event_measurable,
     ``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay]
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.resolved
    [``FormalProof4FHE.HasteBoots.SourceHistoryReadCut.resolved,
     ``FormalProof4FHE.HasteBoots.ContextAtFirstRead.take_succ]
  requires ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_logs
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_entries,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys_eq_native,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.resolved]
  for name in [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys,``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys_eq_native,``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.view,``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.entries,``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.replay,``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.update_unobserved,``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.event_measurable,``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.resolved,``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_logs] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "context association must not assume adaptive uniformity or extension-field sampling"


namespace ProgramSourceReadCutCases
open FormalProof4FHE.HasteBoots
open SourceHistoryReadCutCases
private def world : InputIndexedOracle.World := fun _ => 0
private def program : OracleProgram.Program Unit :=
  .hash [7] (fun _ => .read input 99 1 (fun _ => .hash [8] (fun _ => .pure ())))
private def first : ProgramFirstStreamRead.First program world input :=
  ⟨1,99,1,(fun _ => .hash [8] (fun _ => .pure ())),rfl,rfl,rfl,by decide,rfl⟩
example : (ProgramSourceReadCut.entries program 1 world).map (fun entry => entry.1.2 0) = [2,2] := by decide +kernel
example : (ProgramSourceReadCut.entries program 1 world).map (fun entry => entry.2.length) = [1,1] := by decide +kernel
example : (ProgramSourceReadCut.entries program 0 world).length = 0 := rfl
example : (ProgramSourceReadCut.entries program 2 world).length = 0 := rfl
example : ∀ entry ∈ ProgramSourceReadCut.entries program first.position world,
    SourceHistoryOwnerLog.selected (OracleProgram.run program world).run.2 entry.1.1 entry.1.2 = entry.2 :=
  ProgramSourceReadCut.first_logs (fun _ => 0) first
-- Changing the about-to-be-read byte cannot alter the actual pre-read view.
example : ProgramSourceReadCut.entries program 1 (Function.update world (.inl (input,99)) 1) =
    ProgramSourceReadCut.entries program 1 world :=
  ProgramSourceReadCut.update_unobserved program 1 world (.inl (input,99)) 1 (by decide +kernel)
example (reference : List (NativeCanonicalLookupWire.Source × NativeRootFamilySourceSelection.Log)) :
    MeasurableSet {world | ProgramSourceReadCut.entries program 1 world = reference} :=
  ProgramSourceReadCut.event_measurable program 1 (fun entries => entries = reference)
end ProgramSourceReadCutCases

namespace InheritedProgramSourceCases
open FormalProof4FHE.HasteBoots
open SourceHistoryReadCutCases (context root keys frame)
private def world : InputIndexedOracle.World := fun _ => 0
private def parentFrames : List TranscriptFrame.Frame :=
  [frame,⟨6,[],[]⟩,⟨2,NativeTranscript.utf8 "classical child seed",TranscriptFrame.littleEndian 8 64⟩]
private def parentInput := TranscriptFrame.encodeMany parentFrames
private def childFrames := NativeChildSeedView.seededFrames (fun _ => 0) [] [] (fun _ => 0)
private def childInput := TranscriptFrame.encodeMany childFrames
private theorem parentValid : ∀ candidate ∈ parentFrames, TranscriptFrame.Valid candidate := by
  intro candidate member
  simp only [parentFrames,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> unfold TranscriptFrame.Valid <;> decide +kernel
private theorem childValid : ∀ candidate ∈ childFrames, TranscriptFrame.Valid candidate := by
  intro candidate member
  simp only [childFrames,NativeChildSeedView.seededFrames,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold TranscriptFrame.Valid <;> decide +kernel
private theorem parsed : NativeParentInputView.parseParent parentInput = some parentFrames :=
  NativeParentInputView.parseParent_complete [frame] [] [] parentValid
private theorem mentioned : (context,root) ∈ NativeParentLedger.direct parentInput := by
  change (context,root) ∈ (NativeRootInputView.raw (TranscriptFrame.encodeMany parentFrames)).getD []
  rw [NativeRootInputView.raw_complete parentFrames parentValid]
  have included : keys.val.Sublist (NativeRootInputView.mentions parentFrames) :=
    NativeRootInputView.head_sources frame [⟨6,[],[]⟩,⟨2,NativeTranscript.utf8 "classical child seed",TranscriptFrame.littleEndian 8 64⟩]
      keys.val (NativeRootInputView.registry_complete keys)
  exact included.subset (show (context,root) ∈ keys.val from List.mem_cons_self)
private theorem quote : NativeChildSeedView.quote childInput = some (InputIndexedOracle.block world parentInput 0 64) :=
  NativeChildSeedView.quote_complete (fun _ => 0) [] [] (fun _ => 0) [] (by simpa only [childFrames,List.append_nil] using childValid)
private def program : OracleProgram.Program Unit :=
  .start parentInput (.read parentInput 0 1 (fun _ => .read childInput 99 1 (fun _ => .pure ())))
private def first : ProgramFirstStreamRead.First program world childInput :=
  ⟨2,99,1,(fun _ => .pure ()),rfl,rfl,by decide +kernel,by decide,rfl⟩
private theorem known : NativeSourceLineage.Known world (OracleProgram.runPrefix 2 program world).run.2 parentInput (context,root) :=
  .later [.start parentInput] [.output parentInput 0 [0]] parentInput (context,root)
    (.direct [] (.start parentInput) parentFrames parsed (context,root) mentioned)
private theorem resolved : (context,root) ∈ ProgramSourceReadCut.sourceKeys (OracleProgram.runPrefix 2 program world).run.2 childInput :=
  NativeSourceLineage.resolve_known_source known (OracleProgram.prefix_replay 2 program |>.truthful world) childInput quote
-- A partial parent-seed read is retained in the old cache; inheritance uses it.
example : (context,root) ∈ ProgramSourceReadCut.sourceKeys (OracleProgram.runPrefix 2 program world).run.2 childInput := resolved
example : ((context,root),SourceHistoryOwnerLog.selected (OracleProgram.runPrefix 2 program world).run.2 context root) ∈
    ProgramSourceReadCut.entries program first.position world := by
  rw [ProgramSourceReadCut.first_entries first]
  exact List.mem_map.mpr ⟨(context,root),resolved,rfl⟩
example : ∀ entry ∈ ProgramSourceReadCut.entries program first.position world,
    SourceHistoryOwnerLog.selected (OracleProgram.run program world).run.2 entry.1.1 entry.1.2 = entry.2 :=
  ProgramSourceReadCut.first_logs (fun _ => 0) first
-- Parent discovery after an orphan read does not backdate its source view.
example : (ProgramSourceReadCut.entries (.read childInput 99 1 (fun _ => .start parentInput (.pure ()))) 0 world).length = 0 := by decide +kernel
example : ProgramSourceReadCut.entries (.read childInput 99 0 (fun _ => .pure ())) 0 world = [] := rfl
end InheritedProgramSourceCases
