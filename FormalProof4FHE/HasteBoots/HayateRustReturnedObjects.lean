module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Transcripts
public import FormalProof4FHE.HasteBoots.HayateRustSource.Returns

@[expose] public section
/-!
# Recovered WHIR visitor signatures and returned transcript ports
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReturnedObjects

open HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i : Nat}
theorem receivers (h : returnsTranscript i = true) :
    i = trustedParent.id ∨ i = multChild.id ∨ i = beginDeferred.id ∨ i = lookupChild.id := by
  unfold returnsTranscript at h
  split at h <;> first | contradiction | decide +kernel

theorem port (h : returnsTranscript i = true) :
    let child := i != trustedParent.id
    (0,child) ∈ (Transcripts.book i).summary.ports ∧
    (Transcripts.book i).locals 0 = some child := by
  rcases receivers h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem rounds (h : visitsWhirRounds i = true) :
    i = helper73.id ∨ i = helper81.id ∨ i = helper85.id ∨
    i = helper86.id ∨ i = helper89.id ∨ i = helper101.id := by
  unfold visitsWhirRounds at h
  split at h <;> first | contradiction | decide +kernel

/-- The six instances have distinct callback targets and identical basic blocks.
    The shared loop passes the previous state to the selected callback. -/
theorem visitor (h : visitsWhirRounds i = true) :
    (methods i).blocks = helper85.blocks.blocks ∧
    (methods i).checked = true ∧
    (library i).plan = helper85.method.plan ∧
    ((library i).sites 2).target = .foreign "mir::return" := by
  rcases rounds h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustReturnedObjects
