module
public import FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog
@[expose] public section

/-! The existing owner selector is already determined before a positive
read which resolves its source. New snapshots contain the old hash log;
existing snapshots keep their original log. The read's bytes and all later
observations cannot change this selection. No new decoder is introduced. -/
namespace FormalProof4FHE.HasteBoots.SourceHistoryReadCut
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeCanonicalLookupWire (Source)
open NativeGoldColumnAuthentication (encoding)
open InputIndexedOracle (Input)
open SourceHistoryOwnerLog (selected)
noncomputable section

theorem selected_eq (dummy : Digest) (history : List Observation) (key : Source) :
    selected history key.1 key.2 = NativeRootFamilySourceSelection.select
      (NativeRootFamilyHistory.reconstruct encoding dummy history) key := by
  unfold selected
  rw [StoredSourceSnapshotSelection.run_value,SourceHistoryOwnerLog.key_view,
    ExecutableSourceHistory.reconstruct_eq encoding dummy]
  exact ExecutableSourceSelection.select_eq _ _

theorem resolved (dummy : Digest) (before after : List Observation) (key : Source)
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (mentioned : key ∈ NativeParentLedger.resolve
      (NativeRootFamilyHistory.reconstruct encoding dummy before).1.1
      (NativeRootFamilyHistory.reconstruct encoding dummy before).1.2 input) :
    selected (before ++ .output input offset values :: after) key.1 key.2 =
      selected before key.1 key.2 := by
  have snapshots := NativeRootFamilySourceSelection.selected_history encoding dummy before after key input offset values positive mentioned
  exact (SourceHistoryOwnerLog.of_snapshot dummy _ key.1 key.2 0 _ (snapshots 0)).trans
    (selected_eq dummy before key).symm

theorem direct (dummy : Digest) (before after : List Observation) (key : Source)
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (mentioned : key ∈ NativeParentLedger.direct input) :
    selected (before ++ .output input offset values :: after) key.1 key.2 =
      selected before key.1 key.2 :=
  resolved dummy before after key input offset values positive (List.mem_append_left _ mentioned)

end
end FormalProof4FHE.HasteBoots.SourceHistoryReadCut
