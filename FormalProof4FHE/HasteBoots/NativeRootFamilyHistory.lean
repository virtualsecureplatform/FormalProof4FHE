module

public import FormalProof4FHE.HasteBoots.NativeRootFamilyState
@[expose] public section

/-! Complete-history reconstruction retains every native height at the same first resolved positive-read hash log. Positive raw observations derive snapshots without an input checkpoint certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeRootFamilyHistory
open NativeMerkleShapeFamily (Tag Height shape)
open NativeRootFamilyState (State record)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input)
open MerkleTreeMultiExtractability
noncomputable section
variable {Payload : Type}

def initial : State := ((NativeParentLedger.empty,NativeShakeCache.empty),CheckpointExecution.empty shape)
def reconstruct (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (history : List Observation) : State :=
  history.foldl (record enc dummy) initial

/-- A key that becomes frozen after a prefix has a first resolved read
with a nonempty response in the continuation. -/
theorem first_resolved_read_of_frozen
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (prelude suffix : List Observation) (key : NativeCanonicalLookupWire.Source)
    (fresh : key ∉ (reconstruct enc dummy prelude).1.1.frozen)
    (frozen : key ∈ (reconstruct enc dummy (prelude ++ suffix)).1.1.frozen) :
    ∃ (earlier later : List Observation) (input : Input) (offset : ℕ) (bytes : Input),
      suffix = earlier ++ .output input offset bytes :: later ∧ bytes ≠ [] ∧
      let state := reconstruct enc dummy (prelude ++ earlier)
      key ∈ NativeParentLedger.resolve state.1.1 state.1.2 input ∧ key ∉ state.1.1.frozen := by
  have discover_frozen (state : State) (input : Input) :
      (NativeParentLedger.discover state.1.1 state.1.2 input).frozen = state.1.1.frozen := by
    unfold NativeParentLedger.discover
    split <;> rfl
  induction suffix generalizing prelude with
  | nil => exact (fresh (by simpa only [List.append_nil] using frozen)).elim
  | cons entry rest ih =>
    by_cases next : key ∈ (reconstruct enc dummy (prelude ++ [entry])).1.1.frozen
    · have step : key ∈ (record enc dummy (reconstruct enc dummy prelude) entry).1.1.frozen :=
        by simpa only [reconstruct, List.foldl_append, List.foldl_cons, List.foldl_nil] using next
      cases entry with
      | start input =>
        exact (fresh (by simpa only [record, NativeParentHistory.record, discover_frozen] using step)).elim
      | hash input bytes =>
        exact (fresh (by simpa only [record, NativeParentHistory.record, discover_frozen] using step)).elim
      | output input offset bytes =>
        by_cases empty : bytes = []
        · simp only [record, NativeParentHistory.record, empty, ite_true, discover_frozen] at step
          exact (fresh step).elim
        · simp only [record, NativeParentHistory.record, empty, ite_false,
            NativeParentLedger.prepare_frozen, Finset.mem_union, List.mem_toFinset] at step
          refine ⟨[], rest, input, offset, bytes, rfl, empty, ?_⟩
          simpa only [List.append_nil] using And.intro (step.resolve_left fresh) fresh
    · have final : key ∈ (reconstruct enc dummy ((prelude ++ [entry]) ++ rest)).1.1.frozen := by
        simpa only [List.append_assoc, List.singleton_append] using frozen
      obtain ⟨earlier, later, input, offset, bytes, split, positive, resolved⟩ :=
        ih (prelude ++ [entry]) next final
      refine ⟨entry :: earlier, later, input, offset, bytes, ?_, positive, ?_⟩
      · rw [split, List.cons_append]
      · simpa only [List.append_assoc, List.singleton_append] using resolved

/-- Every height for a key is retained at one common pre-read log. -/
def Covered (state : State) : Prop := ∀ key ∈ state.1.1.frozen,
  ∃ log : MerkleTreeExtractor.QueryLog Input Digest, ∀ index : Height,
    ⟨(key.1,index),⟨key.2,log⟩⟩ ∈ state.2.checkpoints.checkpoints

theorem record_retains (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (state : State) (entry : Observation) (tag : Tag)
    (checkpoint : Checkpoint Input Digest (MerklePayloadCheckpoints.configuration shape) tag)
    (present : ⟨tag,checkpoint⟩ ∈ state.2.checkpoints.checkpoints) :
    ⟨tag,checkpoint⟩ ∈ (record enc dummy state entry).2.checkpoints.checkpoints := by
  cases entry with
  | start input => exact present
  | hash input digest => exact present
  | output input offset values =>
    simp only [record]
    split
    · exact present
    · exact RecordRoots.retains shape _ state.2 tag checkpoint present

theorem fold_retains (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (state : State) (history : List Observation) (tag : Tag)
    (checkpoint : Checkpoint Input Digest (MerklePayloadCheckpoints.configuration shape) tag)
    (present : ⟨tag,checkpoint⟩ ∈ state.2.checkpoints.checkpoints) :
    ⟨tag,checkpoint⟩ ∈ (history.foldl (record enc dummy) state).2.checkpoints.checkpoints := by
  induction history generalizing state with
  | nil => exact present
  | cons entry rest ih => exact ih _ (record_retains enc dummy state entry tag checkpoint present)

/-- Appending observed calls preserves checkpoints with their original frozen logs. -/
theorem reconstruct_append_retains (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (before after : List Observation) (tag : Tag)
    (checkpoint : Checkpoint Input Digest (MerklePayloadCheckpoints.configuration shape) tag)
    (present : ⟨tag, checkpoint⟩ ∈ (reconstruct enc dummy before).2.checkpoints.checkpoints) :
    ⟨tag, checkpoint⟩ ∈ (reconstruct enc dummy (before ++ after)).2.checkpoints.checkpoints := by
  simpa only [reconstruct, List.foldl_append] using
    fold_retains enc dummy (reconstruct enc dummy before) after tag checkpoint present

theorem record_covered (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (state : State) (entry : Observation) (covered : Covered state) : Covered (record enc dummy state entry) := by
  unfold Covered at covered ⊢
  cases entry with
  | start input =>
    change ∀ key ∈ (NativeParentLedger.discover state.1.1 state.1.2 input).frozen, _
    rw [NativeParentLedger.discover_frozen]
    exact covered
  | hash input digest =>
    change ∀ key ∈ (NativeParentLedger.discover state.1.1 state.1.2 input).frozen, _
    rw [NativeParentLedger.discover_frozen]
    exact covered
  | output input offset values =>
    by_cases empty : values = []
    · simpa only [record,NativeParentHistory.record,empty,ite_true,NativeParentLedger.discover_frozen] using covered
    · simp only [record,NativeParentHistory.record,empty,ite_false]
      intro key member
      by_cases old : key ∈ state.1.1.frozen
      · obtain ⟨log,present⟩ := covered key old
        exact ⟨log,fun index => RecordRoots.retains shape _ state.2 (key.1,index) ⟨key.2,log⟩ (present index)⟩
      · have requested : key ∈ (NativeParentLedger.prepare state.1.1 state.1.2 input).requests := by
          apply (NativeParentLedger.prepare_mem _ _ _ _).mpr
          rw [NativeParentLedger.prepare_frozen] at member
          exact ⟨List.mem_toFinset.mp ((Finset.mem_union.mp member).resolve_left old),old⟩
        exact ⟨state.2.hash.log,fun index => RecordRoots.recorded shape _ state.2 ((key.1,index),key.2)
          (NativeMerkleShapeFamily.requests_member _ key requested index)⟩

theorem fold_covered (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (state : State) (history : List Observation) (covered : Covered state) :
    Covered (history.foldl (record enc dummy) state) := by
  induction history generalizing state with
  | nil => exact covered
  | cons entry rest ih => exact ih _ (record_covered enc dummy state entry covered)

theorem initial_covered : Covered initial := by
  intro key member
  exact False.elim (Finset.notMem_empty key member)

theorem reconstruct_covered (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (history : List Observation) :
    Covered (reconstruct enc dummy history) := fold_covered enc dummy initial history initial_covered

theorem read_snapshot (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (before after : List Observation) (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (key : NativeCanonicalLookupWire.Source)
    (resolved : key ∈ NativeParentLedger.resolve (reconstruct enc dummy before).1.1 (reconstruct enc dummy before).1.2 input) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest, ∀ index : Height,
      ⟨(key.1,index),⟨key.2,log⟩⟩ ∈ (reconstruct enc dummy (before ++ .output input offset values :: after)).2.checkpoints.checkpoints := by
  have frozen : key ∈ (record enc dummy (reconstruct enc dummy before) (.output input offset values)).1.1.frozen := by
    simp only [record,NativeParentHistory.record,positive,ite_false]
    exact NativeParentLedger.prepare_remembers _ _ input key resolved
  obtain ⟨log,present⟩ := record_covered enc dummy _ (.output input offset values) (reconstruct_covered enc dummy before) key frozen
  refine ⟨log,fun index => ?_⟩
  simpa only [reconstruct,List.foldl_append,List.foldl_cons] using
    fold_retains enc dummy (record enc dummy (reconstruct enc dummy before) (.output input offset values)) after (key.1,index) ⟨key.2,log⟩ (present index)

/-- The checkpoint exposed by a positive read is fixed by the history and
input before the returned bytes are known. An existing checkpoint is retained. -/
theorem checkpoint_at_known_read (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (before : List Observation) (input : Input) (key : NativeCanonicalLookupWire.Source)
    (known : key ∈ NativeParentLedger.resolve
      (reconstruct enc dummy before).1.1 (reconstruct enc dummy before).1.2 input) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ∀ (offset : ℕ) (values : Input), values ≠ [] → ∀ (after : List Observation) (index : Height),
        ⟨(key.1, index), ⟨key.2, log⟩⟩ ∈
          (reconstruct enc dummy (before ++ .output input offset values :: after)).2.checkpoints.checkpoints := by
  let state := reconstruct enc dummy before
  suffices ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ∀ (offset : ℕ) (values : Input), values ≠ [] → ∀ index : Height,
        ⟨(key.1, index), ⟨key.2, log⟩⟩ ∈ (record enc dummy state (.output input offset values)).2.checkpoints.checkpoints by
    obtain ⟨log, captured⟩ := this
    refine ⟨log, fun offset values positive after index => ?_⟩
    simpa only [state, reconstruct, List.foldl_append, List.foldl_cons] using
      fold_retains enc dummy (record enc dummy state (.output input offset values)) after
        (key.1, index) ⟨key.2, log⟩ (captured offset values positive index)
  by_cases old : key ∈ state.1.1.frozen
  · obtain ⟨log, present⟩ := reconstruct_covered enc dummy before key old
    exact ⟨log, fun offset values _ index =>
      record_retains enc dummy state (.output input offset values) (key.1, index) ⟨key.2, log⟩ (present index)⟩
  · have requested : key ∈ (NativeParentLedger.prepare state.1.1 state.1.2 input).requests :=
      (NativeParentLedger.prepare_mem _ _ _ _).mpr ⟨known, old⟩
    refine ⟨state.2.hash.log, fun offset values positive index => ?_⟩
    simp only [record, positive, ite_false]
    exact RecordRoots.recorded shape _ state.2 ((key.1, index), key.2)
      (NativeMerkleShapeFamily.requests_member _ key requested index)

theorem checkpoint_at_positive_read (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (before : List Observation) (input : Input) (key : NativeCanonicalLookupWire.Source)
    (mentioned : key ∈ NativeParentLedger.direct input) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ∀ (offset : ℕ) (values : Input), values ≠ [] → ∀ (after : List Observation) (index : Height),
        ⟨(key.1, index), ⟨key.2, log⟩⟩ ∈
          (reconstruct enc dummy (before ++ .output input offset values :: after)).2.checkpoints.checkpoints :=
  checkpoint_at_known_read enc dummy before input key (List.mem_append_left _ mentioned)

private def LogsIncluded (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape) : Prop :=
  ∀ tag (checkpoint : Checkpoint Input Digest (MerklePayloadCheckpoints.configuration shape) tag),
    ⟨tag, checkpoint⟩ ∈ state.checkpoints.checkpoints →
    ∀ entry ∈ checkpoint.cumulativeLog, entry ∈ state.hash.log

private theorem roots_logsIncluded (roots : List (Tag × Digest))
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (included : LogsIncluded state) : LogsIncluded (RecordRoots.state shape roots state) := by
  induction roots generalizing state with
  | nil => exact included
  | cons head rest ih =>
    apply ih
    intro tag checkpoint member entry present
    change _ ∈ state.checkpoints.checkpoints ++ [⟨head.1, ⟨head.2, state.hash.log⟩⟩] at member
    rcases List.mem_append.mp member with earlier | added
    · exact included tag checkpoint earlier entry present
    · have equal := List.mem_singleton.mp added
      have logEq := congrArg (fun saved =>
        ((saved :: state.checkpoints.checkpoints).head (by simp)).2.cumulativeLog) equal
      change checkpoint.cumulativeLog = state.hash.log at logEq
      exact logEq ▸ present

/-- Every byte input in a retained checkpoint's frozen log also occurs
in the final native hash log. -/
theorem checkpoint_log_included (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (history : List Observation) (tag : Tag)
    (checkpoint : Checkpoint Input Digest (MerklePayloadCheckpoints.configuration shape) tag)
    (member : ⟨tag, checkpoint⟩ ∈ (reconstruct enc dummy history).2.checkpoints.checkpoints) :
    ∀ entry ∈ checkpoint.cumulativeLog, entry ∈ (reconstruct enc dummy history).2.hash.log := by
  have fold (entries : List Observation) (state : State) (valid : LogsIncluded state.2) :
      LogsIncluded (entries.foldl (record enc dummy) state).2 := by
    induction entries generalizing state with
    | nil => exact valid
    | cons action rest ih =>
      apply ih
      cases action with
      | start => exact valid
      | hash input digest =>
        intro tag checkpoint member entry present
        exact List.mem_append_left _ (valid tag checkpoint member entry present)
      | output input offset values =>
        unfold record
        dsimp only
        split
        · exact valid
        · exact roots_logsIncluded _ _ valid
  exact fold history initial (by
    intro tag checkpoint impossible
    exact (List.not_mem_nil impossible).elim) tag checkpoint member

/-- Reconstructing the root family introduces no hash inputs beyond the observed hash calls. -/
theorem hash_log_input_observed (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (history : List Observation) (entry : (_query : Input) × Digest)
    (member : entry ∈ (reconstruct enc dummy history).2.hash.log) :
    ∃ digest, .hash entry.1 digest ∈ history := by
  have fold (entries : List Observation) (state : State)
      (included : entry ∈ (entries.foldl (record enc dummy) state).2.hash.log) :
      entry ∈ state.2.hash.log ∨ ∃ digest, .hash entry.1 digest ∈ entries := by
    induction entries generalizing state with
    | nil => exact Or.inl included
    | cons action rest ih =>
      rcases ih (record enc dummy state action) included with current | ⟨digest, later⟩
      · cases action with
        | start => exact Or.inl current
        | hash input digest =>
          change entry ∈ state.2.hash.log ++ [⟨input, JointHashCache.decode digest⟩] at current
          rcases List.mem_append.mp current with old | fresh
          · exact Or.inl old
          · have same := List.mem_singleton.mp fresh
            exact Or.inr ⟨digest, by rw [same]; exact List.mem_cons_self⟩
        | output input offset values =>
          unfold record at current
          dsimp only at current
          split at current
          · exact Or.inl current
          · rw [RecordRoots.hash_eq] at current
            exact Or.inl current
      · exact Or.inr ⟨digest, List.mem_cons_of_mem _ later⟩
  exact (fold history initial member).resolve_left List.not_mem_nil

/-- An actual raw/off-path read supplies all height snapshots; no checkpoint certificate is an input. -/
theorem direct_snapshot (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (history : List Observation) (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (observed : .output input offset values ∈ history) (key : NativeCanonicalLookupWire.Source)
    (mentioned : key ∈ NativeParentLedger.direct input) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest, ∀ index : Height,
      ⟨(key.1,index),⟨key.2,log⟩⟩ ∈ (reconstruct enc dummy history).2.checkpoints.checkpoints := by
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp observed
  exact read_snapshot enc dummy before after input offset values positive key (List.mem_append_left _ mentioned)
end
end FormalProof4FHE.HasteBoots.NativeRootFamilyHistory
