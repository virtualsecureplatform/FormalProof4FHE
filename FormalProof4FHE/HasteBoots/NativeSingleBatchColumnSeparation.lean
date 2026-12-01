module
public import FormalProof4FHE.HasteBoots.SingleOpeningColumnInputView
public import FormalProof4FHE.HasteBoots.NativeGoldBatchColumnInputView
public import FormalProof4FHE.HasteBoots.SingleOpeningChallengeLink
public import FormalProof4FHE.HasteBoots.NativeGoldBatchChallengeLink
import all FormalProof4FHE.HasteBoots.NativeTranscript
import all Init.Data.String.Defs
@[expose] public section

/-! The native single and batch column inputs have disjoint accepted parsing
languages because their preceding response-frame labels differ. The outer
column labels coincide. This is exact byte separation; oracle freshness and
first-read eligibility still have to be established in the enclosing run. -/
namespace FormalProof4FHE.HasteBoots.NativeSingleBatchColumnSeparation
open InputIndexedOracle (Input)

theorem parse_disjoint (input : Input) (single : SingleOpeningColumnInputView.View)
    (batch : NativeGoldBatchColumnInputView.View)
    (singleParsed : SingleOpeningColumnInputView.parse input = some single)
    (batchParsed : NativeGoldBatchColumnInputView.parse input = some batch) : False := by
  obtain ⟨index,singleIndex,singleRead⟩ := Option.bind_eq_some_iff.mp singleParsed
  obtain ⟨other,batchIndex,batchRead⟩ := Option.bind_eq_some_iff.mp batchParsed
  have same := Option.some.inj (singleIndex.symm.trans batchIndex)
  cases same
  obtain ⟨_,⟨singleBefore,singleShape⟩,_⟩ := SingleOpeningColumnInputView.readIndex_sound index single singleRead
  obtain ⟨_,⟨batchBefore,batchShape⟩,_⟩ := NativeGoldBatchColumnInputView.readIndex_sound index batch batchRead
  have last := congrArg List.getLast? (singleShape.symm.trans batchShape)
  simp only [List.getLast?_append,List.getLast?_singleton] at last
  have label := congrArg TranscriptFrame.Frame.label (Option.some.inj last)
  have different : NativeTranscript.utf8 "mw linear responses" ≠
      NativeTranscript.utf8 "mw batch linear responses" := by decide +kernel
  exact different label

theorem inputs_ne (singleInput batchInput : Input) (single : SingleOpeningColumnInputView.View)
    (batch : NativeGoldBatchColumnInputView.View)
    (singleParsed : SingleOpeningColumnInputView.parse singleInput = some single)
    (batchParsed : NativeGoldBatchColumnInputView.parse batchInput = some batch) : singleInput ≠ batchInput := by
  intro same
  subst batchInput
  exact parse_disjoint singleInput single batch singleParsed batchParsed

theorem linked_inputs_ne (singleInput batchInput : Input) (single : SingleOpeningChallengeLink.View)
    (batch : NativeGoldBatchChallengeLink.View)
    (singleParsed : SingleOpeningChallengeLink.parse singleInput = some single)
    (batchParsed : NativeGoldBatchChallengeLink.parse batchInput = some batch) : singleInput ≠ batchInput := by
  apply inputs_ne singleInput batchInput single.column batch.column
  · exact (SingleOpeningChallengeLink.parse_sound singleInput single singleParsed (fun _ => 0)).1
  · exact (NativeGoldBatchChallengeLink.parse_sound batchInput batch batchParsed (fun _ => 0)).1

end FormalProof4FHE.HasteBoots.NativeSingleBatchColumnSeparation
