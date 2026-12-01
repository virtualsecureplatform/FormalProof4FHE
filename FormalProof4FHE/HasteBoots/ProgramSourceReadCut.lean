module
public import FormalProof4FHE.HasteBoots.SourceHistoryReadCut
public import FormalProof4FHE.HasteBoots.ContextAtFirstRead
public import FormalProof4FHE.HasteBoots.OracleProgramHistory
@[expose] public section

/-! Ordered source/log entries computed from the actual residual read and
its earlier observations. Resolution uses the old parent metadata and owned byte cache, retaining
compatible inherited sources and repeated slots. At an actual
first positive read every entry agrees with the complete history's immutable
owner selector, including when that read is an earlier off-path prequery. -/
namespace FormalProof4FHE.HasteBoots.ProgramSourceReadCut
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeCanonicalLookupWire (Source)
open NativeRootFamilySourceSelection (Log)
open InputIndexedOracle (Input World Coordinate Byte)
open OracleProgram (Program run runPrefix nextRequest)
open SourceHistoryOwnerLog (selected)
noncomputable section

/-- Resolve against the old parent metadata and owned byte cache only. -/
def sourceKeys (history : List Observation) (input : Input) : List Source :=
  let state := history.foldl NativeParentHistory.record (NativeParentLedger.empty,NativeShakeCache.empty)
  NativeParentLedger.resolve state.1 state.2 input

theorem sourceKeys_eq_native (dummy : Digest) (history : List Observation) (input : Input) :
    sourceKeys history input = NativeParentLedger.resolve
      (NativeRootFamilyHistory.reconstruct NativeGoldColumnAuthentication.encoding dummy history).1.1
      (NativeRootFamilyHistory.reconstruct NativeGoldColumnAuthentication.encoding dummy history).1.2 input := by
  simp only [sourceKeys,NativeRootFamilyHistory.reconstruct,NativeRootFamilyHistory.initial,NativeRootFamilyState.fold_parent]

theorem direct_sourceKeys (history : List Observation) (input : Input) :
    (NativeParentLedger.direct input).Sublist (sourceKeys history input) := List.sublist_append_left _ _

def view {A : Type} (packet : (Program A ⊕ A) × List Observation) : List (Source × Log) :=
  match nextRequest packet.1 with
  | some (.read input _ count) =>
      if 0 < count then (sourceKeys packet.2 input).map (fun key => (key,selected packet.2 key.1 key.2)) else []
  | _ => []

def entries {A : Type} (program : Program A) (position : ℕ) (world : World) : List (Source × Log) :=
  view (runPrefix position program world).run

theorem replay {A : Type} (program : Program A) (position : ℕ) (world other : World)
    (agrees : ObservationReplay.Agrees other (runPrefix position program world).run.2) :
    entries program position other = entries program position world :=
  congrArg view ((OracleProgram.prefix_replay position program).replay world other agrees)

theorem update_unobserved {A : Type} (program : Program A) (position : ℕ) (world : World)
    (coordinate : Coordinate) (value : Byte)
    (unobserved : coordinate ∉ ObservationReplay.footprint (runPrefix position program world).run.2) :
    entries program position (Function.update world coordinate value) = entries program position world :=
  congrArg view (OracleProgram.prefix_update_unobserved position program world coordinate value unobserved)

theorem event_measurable {A : Type} (program : Program A) (position : ℕ) (event : List (Source × Log) → Prop) :
    MeasurableSet {world | event (entries program position world)} := by
  apply OracleProgramHistory.event_measurable (OracleProgram.prefix_replay position program)
    (fun packet _ => event (view packet))
  intro packet
  by_cases yes : event (view packet)
  · simp only [yes,Set.ofPred_true]
    exact MeasurableSet.univ
  · simp only [yes,Set.ofPred_false]
    exact MeasurableSet.empty

theorem first_entries {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) :
    entries program first.position world = (sourceKeys (runPrefix first.position program world).run.2 input).map
      (fun key => (key,selected (runPrefix first.position program world).run.2 key.1 key.2)) := by
  simp only [entries,view,first.active,nextRequest,first.positive,ite_true]

private theorem decomposition {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) :
    (run program world).run.2 = (runPrefix first.position program world).run.2 ++
      .output input first.offset (InputIndexedOracle.bytes world input first.offset first.count) ::
        (run program world).run.2.drop (first.position+1) := by
  have split := List.take_append_drop (first.position+1) (run program world).run.2
  rw [ContextAtFirstRead.take_succ _ _ _ first.outputAt,←first.history,List.append_assoc,List.singleton_append] at split
  exact split.symm

theorem resolved {A : Type} (dummy : Digest) {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (key : Source)
    (mentioned : key ∈ NativeParentLedger.resolve
      (NativeRootFamilyHistory.reconstruct NativeGoldColumnAuthentication.encoding dummy (runPrefix first.position program world).run.2).1.1
      (NativeRootFamilyHistory.reconstruct NativeGoldColumnAuthentication.encoding dummy (runPrefix first.position program world).run.2).1.2 input) :
    selected (run program world).run.2 key.1 key.2 =
      selected (runPrefix first.position program world).run.2 key.1 key.2 := by
  rw [decomposition first]
  exact SourceHistoryReadCut.resolved dummy _ _ key input first.offset _
    (List.ne_nil_of_length_pos (by simpa only [InputIndexedOracle.bytes_length] using first.positive)) mentioned

theorem first_logs {A : Type} (dummy : Digest) {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) :
    ∀ entry ∈ entries program first.position world,
      selected (run program world).run.2 entry.1.1 entry.1.2 = entry.2 := by
  intro entry member
  rw [first_entries first] at member
  obtain ⟨key,mentioned,rfl⟩ := List.mem_map.mp member
  rw [sourceKeys_eq_native dummy] at mentioned
  exact resolved dummy first key mentioned

end
end FormalProof4FHE.HasteBoots.ProgramSourceReadCut
