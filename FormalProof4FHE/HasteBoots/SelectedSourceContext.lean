module
public import FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead
public import FormalProof4FHE.HasteBoots.ContextAtResolvedRead
@[expose] public section

/-! Selected source entries identify the original parameter-context preimage
in the old hash cache, outside the existing late-context event. Successful
context collection retains each original context call's observations. -/
namespace FormalProof4FHE.HasteBoots.SelectedSourceContext
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle)
open NativeCanonicalLookupWire (Source)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

theorem contexts_log {C : Type} (row : RowDescription C) (registry : List (Oracle C)) (world : World)
    (sources : List Source) (computed : (run (NativeSharedLookupParent.contexts row registry) world).run.1 = some sources)
    (entry : Oracle C) (member : entry ∈ registry) :
    (run (NativeBrakedownContext.context row entry.parameters) world).run.2.Sublist
      (run (NativeSharedLookupParent.contexts row registry) world).run.2 := by
  induction registry generalizing sources with
  | nil => cases member
  | cons head rest ih =>
    simp only [NativeSharedLookupParent.contexts,OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
    cases contextAt : (run (NativeBrakedownContext.context row head.parameters) world).run.1 with
    | none => simp only [contextAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some digest =>
      simp only [contextAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil] at computed ⊢
      obtain ⟨tail,tailAt,_⟩ := Option.map_eq_some_iff.mp computed
      rcases List.mem_cons.mp member with same | later
      · subst entry
        exact List.sublist_append_left _ _
      · exact (ih tail tailAt later).trans (List.sublist_append_right _ _)

theorem resolved {A : Type} (program : Program A) (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First program world input) (key : Source)
    (selected : (key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) ∈
      ProgramSourceReadCut.entries program first.position world) :
    key ∈ ProgramSourceReadCut.sourceKeys (runPrefix first.position program world).run.2 input := by
  rw [ProgramSourceReadCut.first_entries first] at selected
  obtain ⟨original,present,same⟩ := List.mem_map.mp selected
  have equal := congrArg Prod.fst same
  change original = key at equal
  rw [← equal]
  exact present

theorem cached {A : Type} (program : Program A) (world : World) (input : Input) (key : Source)
    (selected : NativeLookupScalarFirstRead.AtFirst program world input key)
    (parameters : Parameters NativeGoldBlockCode.Stored)
    (computed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.1 = some key.1)
    (observed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.2.Sublist (run program world).run.2) :
    (∃ first : ProgramFirstStreamRead.First program world input,
      (key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) ∈
        ProgramSourceReadCut.entries program first.position world ∧
      SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
        SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2 ∧
      (JointHashCache.project (runPrefix first.position program world).run.2).cache (GoldContextInput.bytes parameters) = some key.1) ∨
      ProgramContextTarget.Bad program world := by
  obtain ⟨first,registered,owner⟩ := selected
  rcases ContextAtResolvedRead.cached_or_bad program world input first parameters key computed observed
      (resolved program world input first key registered) with available | bad
  · exact Or.inl ⟨first,registered,owner,available⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.SelectedSourceContext
