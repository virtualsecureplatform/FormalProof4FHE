module

public import FormalProof4FHE.HasteBoots.NativeGoldRawRequests
public import FormalProof4FHE.HasteBoots.ColumnOpening

@[expose] public section

/-! Freeze original raw Rows first, then interpret their coordinates in the
field. Hash inputs never serialize a projected field list. Semantic transport
failure is charged to the existing joint root-wide availability event. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRawAvailability

open NativeGoldRawRequests (Request)
open NativeGoldColumnAuthentication (encoding)
open NativeRootMessage (Digest)
open NativeLookupRequestWire (Row)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeBrakedownParameters (Geometry)
open InputIndexedOracle (Input)
open OracleSpec OracleComp BinaryTree MerkleTreeMultiExtractability

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

def emptyRow : Row := ⟨[],by decide⟩

noncomputable section
open scoped BigOperators

def frozenRaw {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (tag : Cfg)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) tag)
    (position : Fin (2^(height tag))) : Row :=
  MerkleAvailability.word encoding dummy emptyRow (height tag) checkpoint.cumulativeLog checkpoint.root position

/-- Preserve the distinction between a missing column and an
authenticated column whose field entries happen to be zero. -/
def frozenPayload {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (tag : Cfg)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) tag)
    (position : Fin (2 ^ height tag)) : Option Row :=
  MerkleAvailability.payloadAt encoding dummy checkpoint.cumulativeLog checkpoint.root
    (SkeletonLeafIndex.perfectEquiv (height tag) position)

def knownColumns {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (tag : Cfg)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) tag) :
    Finset (Fin (2 ^ height tag)) :=
  Finset.univ.filter (fun position => (frozenPayload dummy height tag checkpoint position).isSome)

theorem frozenRaw_eq_of_known {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (tag : Cfg)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) tag)
    (position : Fin (2 ^ height tag)) (known : position ∈ knownColumns dummy height tag checkpoint) :
    ∃ payload, frozenPayload dummy height tag checkpoint position = some payload ∧
      frozenRaw dummy height tag checkpoint position = payload := by
  have present : (frozenPayload dummy height tag checkpoint position).isSome = true :=
    (Finset.mem_filter.mp known).2
  cases recovered : frozenPayload dummy height tag checkpoint position with
  | none => simp only [recovered, Option.isSome_none, Bool.false_eq_true] at present
  | some payload =>
    refine ⟨payload, rfl, ?_⟩
    change (frozenPayload dummy height tag checkpoint position).getD emptyRow = _
    rw [recovered]
    rfl

/-- Query-independent projection of the immutable raw prefix word. Missing
coordinates, including the empty raw fallback, have field value zero. -/
def frozenValue {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (tag : Cfg)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) tag)
    (position : Fin (2^(height tag))) (coordinate : ℕ) : Goldilocks :=
  NativeGoldColumnChecks.view (frozenRaw dummy height tag checkpoint position).val coordinate

def frozenWord {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (tag : Cfg)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) tag)
    (coordinates : ℕ) : Fin (2^(height tag)) → Fin coordinates → Goldilocks :=
  fun position coordinate => frozenValue dummy height tag checkpoint position coordinate.val

/-- An immutable checkpoint fixes any coded completion agreeing with all
its known columns when the missing count is below the code distance. -/
theorem frozen_completion_unique {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (tag : Cfg)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) tag)
    (coordinates : ℕ)
    (C : Set (Fin (2 ^ height tag) → Fin coordinates → Goldilocks))
    (left right : Fin (2 ^ height tag) → Fin coordinates → Goldilocks)
    (leftCoded : left ∈ C) (rightCoded : right ∈ C)
    (leftAgrees : ∀ position ∈ knownColumns dummy height tag checkpoint,
      frozenWord dummy height tag checkpoint coordinates position = left position)
    (rightAgrees : ∀ position ∈ knownColumns dummy height tag checkpoint,
      frozenWord dummy height tag checkpoint coordinates position = right position)
    (enough : (Finset.univ \ knownColumns dummy height tag checkpoint).card < Code.minDist C) :
    left = right := by
  classical
  refine ColumnOpening.eq_of_partial_columns C (knownColumns dummy height tag checkpoint)
    (frozenWord dummy height tag checkpoint coordinates) left right leftCoded rightCoded 0 0 ?_ ?_ ?_
  · rw [Finset.filter_false_of_mem (fun position member mismatch => mismatch (leftAgrees position member))]
    exact Nat.zero_le _
  · rw [Finset.filter_false_of_mem (fun position member mismatch => mismatch (rightAgrees position member))]
    exact Nat.zero_le _
  · simpa only [Nat.add_zero] using enough

theorem empty_view (coordinate : ℕ) : NativeGoldColumnChecks.view emptyRow.val coordinate = 0 := by
  simp only [NativeGoldColumnChecks.view,emptyRow,List.getElem?_nil,Option.getD_none,
    NativeFieldRepresentation.goldValue,Fin.val_zero,Nat.cast_zero]

theorem frozenPayload_of_no_failure {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ)
    (requests : List (Request height)) (request : Request height) (member : request ∈ requests)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) (fun tag => Skeleton.perfect (height tag)))
    (replayed : ParallelColumnAvailability.Replays encoding height request state.hash.cache)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) request.tag)
    (recorded : ⟨request.tag,checkpoint⟩ ∈ state.checkpoints.checkpoints) (root : checkpoint.root = request.root)
    (noFailure : ¬ParallelColumnAvailability.Failure encoding dummy height requests state) :
    frozenPayload dummy height request.tag checkpoint request.position = some request.payload := by
  by_contra missing
  exact noFailure ⟨request, member, replayed, checkpoint, recorded, root, missing⟩

theorem payload_of_no_failure {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ)
    (requests : List (Request height)) (request : Request height) (member : request ∈ requests)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) (fun tag => Skeleton.perfect (height tag)))
    (replayed : ParallelColumnAvailability.Replays encoding height request state.hash.cache)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) request.tag)
    (recorded : ⟨request.tag,checkpoint⟩ ∈ state.checkpoints.checkpoints) (root : checkpoint.root = request.root)
    (noFailure : ¬ParallelColumnAvailability.Failure encoding dummy height requests state) :
    request.payload = frozenRaw dummy height request.tag checkpoint request.position := by
  have recovered := frozenPayload_of_no_failure dummy height requests request member state
    replayed checkpoint recorded root noFailure
  change request.payload = (frozenPayload dummy height request.tag checkpoint request.position).getD emptyRow
  rw [recovered]
  rfl

theorem values_of_no_failure {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ)
    (requests : List (Request height)) (request : Request height) (member : request ∈ requests)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) (fun tag => Skeleton.perfect (height tag)))
    (replayed : ParallelColumnAvailability.Replays encoding height request state.hash.cache)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) request.tag)
    (recorded : ⟨request.tag,checkpoint⟩ ∈ state.checkpoints.checkpoints) (root : checkpoint.root = request.root)
    (noFailure : ¬ParallelColumnAvailability.Failure encoding dummy height requests state) :
    (fun coordinate => NativeGoldColumnChecks.view request.payload.val coordinate) =
      frozenValue dummy height request.tag checkpoint request.position := by
  rw [payload_of_no_failure dummy height requests request member state replayed checkpoint recorded root noFailure]
  rfl

def Equations (geometry : Geometry) (width : ℕ) (random structured test evaluation : List GoldWord)
    (values : ℕ → Goldilocks) (index : ℕ) : Prop :=
  ∀ lane < width, ∀ component < geometry.blockWidth,
    (∑ row : Fin geometry.rows, NativeGoldColumnChecks.view random (lane*geometry.rows+row.val)*values (row.val*geometry.blockWidth+component)) =
      NativeGoldColumnChecks.view test (lane*geometry.stride+index*geometry.blockWidth+component) ∧
    (∑ row : Fin geometry.rows, NativeGoldColumnChecks.view structured (lane*geometry.rows+row.val)*values (row.val*geometry.blockWidth+component)) =
      NativeGoldColumnChecks.view evaluation (lane*geometry.stride+index*geometry.blockWidth+component)

theorem equations_of_no_failure {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ)
    (requests : List (Request height)) (request : Request height) (member : request ∈ requests)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) (fun tag => Skeleton.perfect (height tag)))
    (replayed : ParallelColumnAvailability.Replays encoding height request state.hash.cache)
    (checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) request.tag)
    (recorded : ⟨request.tag,checkpoint⟩ ∈ state.checkpoints.checkpoints) (root : checkpoint.root = request.root)
    (noFailure : ¬ParallelColumnAvailability.Failure encoding dummy height requests state)
    (geometry : Geometry) (width : ℕ) (random structured test evaluation : List GoldWord)
    (checked : NativeGoldColumnChecks.check geometry width random structured test evaluation request.payload.val request.position.val = true) :
    Equations geometry width random structured test evaluation
      (frozenValue dummy height request.tag checkpoint request.position) request.position.val := by
  have same := payload_of_no_failure dummy height requests request member state replayed checkpoint recorded root noFailure
  rw [same] at checked
  exact (NativeGoldColumnChecks.check_iff _ _ _ _ _ _ _ _).mp checked

structure View {Cfg : Type} (height : Cfg → ℕ) where
  geometry : Geometry
  width : ℕ
  random : List GoldWord
  structured : List GoldWord
  test : List GoldWord
  evaluation : List GoldWord
  requests : List (Request height)

/-- Both native raw coordinate checks pass, but their fixed-prefix semantic
interpretation fails for one matching recorded root. -/
def Failure {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (view : View height)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) (fun tag => Skeleton.perfect (height tag))) : Prop :=
  ∃ request ∈ view.requests, ParallelColumnAvailability.Replays encoding height request state.hash.cache ∧
    ∃ checkpoint : Checkpoint Input Digest
      (MerklePayloadCheckpoints.configuration (fun tag => Skeleton.perfect (height tag))) request.tag,
      ⟨request.tag,checkpoint⟩ ∈ state.checkpoints.checkpoints ∧ checkpoint.root = request.root ∧
      NativeGoldColumnChecks.check view.geometry view.width view.random view.structured view.test view.evaluation request.payload.val request.position.val = true ∧
      ¬Equations view.geometry view.width view.random view.structured view.test view.evaluation
        (frozenValue dummy height request.tag checkpoint request.position) request.position.val

theorem failure_implies_availability {Cfg : Type} (dummy : Digest) (height : Cfg → ℕ) (view : View height)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) (fun tag => Skeleton.perfect (height tag)))
    (failure : Failure dummy height view state) :
    ParallelColumnAvailability.Failure encoding dummy height view.requests state := by
  obtain ⟨request,member,replayed,checkpoint,recorded,root,checked,different⟩ := failure
  by_contra noFailure
  exact different (equations_of_no_failure dummy height view.requests request member state replayed checkpoint recorded root noFailure
    view.geometry view.width view.random view.structured view.test view.evaluation checked)

section Runtime
variable {Cfg : Type} [SampleableType Digest] {ι : Type} {base : OracleSpec ι}

/-- All columns and both families share the existing root-wide hash charge;
projection introduces no additional per-worker/lane/coordinate union loss. -/
theorem failure_le_charge (implBase : QueryImpl base ProbComp) (dummy : Digest) (height : Cfg → ℕ)
    (program : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) (View height))
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) (fun tag => Skeleton.perfect (height tag)))
    (safe : CheckpointCollision.Safe encoding dummy (fun tag => Skeleton.perfect (height tag)) state) :
    Pr{let result ← (simulateQ (CheckpointExecution.handler implBase encoding dummy (fun tag => Skeleton.perfect (height tag))) program).run state}[
      Failure dummy height result.1 result.2] ≤
      ExpectedHazard.charge (CheckpointExecution.handler implBase encoding dummy (fun tag => Skeleton.perfect (height tag)))
        (CheckpointCollision.loss base (fun tag => Skeleton.perfect (height tag))) program state := by
  apply le_trans (prEvent_mono _ _ _ ?_)
    (CheckpointAvailability.disagreement_le_charge implBase encoding dummy (fun tag => Skeleton.perfect (height tag)) program state safe)
  intro result failure
  exact ParallelColumnAvailability.failure_implies_disagreement encoding dummy height _ result.2
    (failure_implies_availability dummy height result.1 result.2 failure)

theorem failure_from_empty_le_charge (implBase : QueryImpl base ProbComp) (dummy : Digest) (height : Cfg → ℕ)
    (program : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) (View height)) :
    Pr{let result ← (simulateQ (CheckpointExecution.handler implBase encoding dummy (fun tag => Skeleton.perfect (height tag))) program).run (CheckpointExecution.empty (fun tag => Skeleton.perfect (height tag)))}[
      Failure dummy height result.1 result.2] ≤
      ExpectedHazard.charge (CheckpointExecution.handler implBase encoding dummy (fun tag => Skeleton.perfect (height tag)))
        (CheckpointCollision.loss base (fun tag => Skeleton.perfect (height tag))) program
        (CheckpointExecution.empty (fun tag => Skeleton.perfect (height tag))) :=
  failure_le_charge implBase dummy height program _ (CheckpointCollision.safe_empty encoding dummy (fun tag => Skeleton.perfect (height tag)))

end Runtime
end
end FormalProof4FHE.HasteBoots.NativeGoldRawAvailability
