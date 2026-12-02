module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementSplit
public import FormalProof4FHE.HasteBoots.HonestMerkleTranscript
@[expose] public section

/-! Honest-setup decoding for the calibrated native Goldilocks PBS verifier.

New in this module (no native Goldilocks key commitment existed): the honest
column commitment of a rectangular table as a function of the oracle world
(`commitment`: the bottom-up SHA-512 Merkle tree of `HonestMerkleTranscript`
over the verifier's own leaf and node encodings), the statement that its hash
observations occur in a history (`Hashed`), and `SetupDecoding`: every root of
the switching key is the commitment, in this world, of the block-encoded
table whose flat reading is the NTT image of the corresponding reference key
row, with the commitment's hash observations in the given history.

Claimed: the definitions; that the commitment is hashed in its own truthful
observation list (`observations_hashed`); that a committed column is the payload frozen under
any checkpoint of that root in a truthful history, or the history is
root-family `Bad` (`payload_or_bad`); invariance of `SetupDecoding` under
worlds agreeing with the history (`setupDecoding_replay`).

Not claimed: a setup program (membership of the hash observations is used; it
follows from a sublist embedding of any program that hashes the tree); the
bootstrapping-key roots, `switchingContext` and the verifier identifier, which
`SetupDecoding` does not constrain; existence of the table for a given
parameter object (it exists when the flat layout has `2*1024` cells, as for
the role-two parameters; not proved here). -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetup
open ConstructedGoldPbsExperiment (Public Reference Decoding statementDecoding)
open ConstructedGoldPbsIncrementSplit (halves)
open NativeGoldColumnAuthentication (encoding)
open NativeMerkleShapeFamily (Tag height shape)
open NativeGoldBatchFamilyAvailability (reconstructed)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored logSize)
open NativeLookupRequestWire (Row)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Cipher)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World sha512)
open BinaryTree OracleSpec OracleComp MerkleTreeExtractability MerkleTreeMultiExtractability
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- Column payloads as leaves of the perfect tree, in left-to-right order. -/
def leaves {size : ℕ} (payload : Fin (2^size) → Row) : LeafData Row (.perfect size) :=
  LeafData.ofFun _ (fun index => payload ((SkeletonLeafIndex.perfectEquiv size).symm index))

/-- All node digests of the honest column tree in `world`. -/
def labels (world : World) {size : ℕ} (payload : Fin (2^size) → Row) : FullData Digest (.perfect size) :=
  HonestMerkleTranscript.tree encoding (sha512 world) (leaves payload)

/-- Root of the honest column tree in `world`. -/
def commitment (world : World) {size : ℕ} (payload : Fin (2^size) → Row) : Digest :=
  (labels world payload).getRootValue

/-- Every hash query of the honest column tree is observed in `history`. -/
def Hashed (world : World) (history : List Observation) {size : ℕ} (payload : Fin (2^size) → Row) : Prop :=
  ∀ entry ∈ HonestMerkleTranscript.queries encoding (leaves payload) (labels world payload),
    Observation.hash entry.1 (List.ofFn entry.2) ∈ history

theorem hashed_mono (world : World) (history later : List Observation) (included : history ⊆ later) {size : ℕ}
    (payload : Fin (2^size) → Row) (hashed : Hashed world history payload) : Hashed world later payload :=
  fun entry member => included (hashed entry member)

/-- The hash observations of the honest column tree, in build order. -/
def observations (world : World) {size : ℕ} (payload : Fin (2^size) → Row) : List Observation :=
  (HonestMerkleTranscript.queries encoding (leaves payload) (labels world payload)).map
    (fun entry => Observation.hash entry.1 (List.ofFn entry.2))

/-- Sanity: the commitment is hashed in its own observations, which are truthful. -/
theorem observations_hashed (world : World) {size : ℕ} (payload : Fin (2^size) → Row) :
    Hashed world (observations world payload) payload ∧ ObservationReplay.Agrees world (observations world payload) := by
  refine ⟨fun entry member => List.mem_map.mpr ⟨entry,member,rfl⟩,?_⟩
  intro entry member
  obtain ⟨query,inside,rfl⟩ := List.mem_map.mp member
  exact congrArg List.ofFn (HonestMerkleTranscript.answered encoding (sha512 world) (leaves payload) query inside).symm

/-- The honest tree is the same in every hash function answering its own queries identically. -/
theorem tree_congr {Payload : Type} (enc : MerkleOracle.Encoding Input Digest Payload) (first second : Input → Digest)
    {s : Skeleton} (payloads : LeafData Payload s)
    (same : ∀ entry ∈ HonestMerkleTranscript.queries enc payloads (HonestMerkleTranscript.tree enc first payloads),
      second entry.1 = entry.2) :
    HonestMerkleTranscript.tree enc second payloads = HonestMerkleTranscript.tree enc first payloads := by
  induction payloads with
  | leaf payload =>
      have answer := same ⟨enc.leaf () payload,first (enc.leaf () payload)⟩ (by
        simp only [HonestMerkleTranscript.tree,LeafData.map,populateUp,HonestMerkleTranscript.queries,List.mem_singleton])
      simp only [HonestMerkleTranscript.tree,LeafData.map,populateUp]
      exact congrArg FullData.leaf answer
  | internal left right ihLeft ihRight =>
      simp only [HonestMerkleTranscript.tree,LeafData.map,populateUp,HonestMerkleTranscript.queries,List.mem_append,
        List.mem_singleton] at same
      have leftSame := ihLeft (fun entry member => same entry (Or.inl (Or.inl member)))
      have rightSame := ihRight (fun entry member => same entry (Or.inl (Or.inr member)))
      have parent := same _ (Or.inr rfl)
      simp only [HonestMerkleTranscript.tree] at leftSame rightSame
      simp only [HonestMerkleTranscript.tree,LeafData.map,populateUp,leftSame,rightSame]
      exact congrArg (fun digest => FullData.internal digest _ _) parent

/-- A world agreeing with a history that contains the commitment computes the same tree. -/
theorem labels_replay (world other : World) (history : List Observation) (agrees : ObservationReplay.Agrees other history)
    {size : ℕ} (payload : Fin (2^size) → Row) (hashed : Hashed world history payload) :
    labels other payload = labels world payload :=
  tree_congr encoding (sha512 world) (sha512 other) (leaves payload) (fun entry member =>
    List.ofFn_injective (agrees _ (hashed entry member)))

theorem hashed_replay (world other : World) (history : List Observation) (agrees : ObservationReplay.Agrees other history)
    {size : ℕ} (payload : Fin (2^size) → Row) (hashed : Hashed world history payload) :
    commitment other payload = commitment world payload ∧ Hashed other history payload := by
  have same := labels_replay world other history agrees payload hashed
  refine ⟨congrArg FullData.getRootValue same,?_⟩
  unfold Hashed
  rw [same]
  exact hashed

/-- Every leaf of an honest tree whose queries are cached has an authentication chain to the root. -/
theorem chain {Payload : Type} (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) {s : Skeleton}
    (payloads : LeafData Payload s) (digests : FullData Digest s) (cache : (Input →ₒ Digest).QueryCache)
    (known : ∀ entry ∈ HonestMerkleTranscript.queries enc payloads digests, cache entry.1 = some entry.2)
    (index : SkeletonLeafIndex s) :
    ∃ proof : List.Vector Digest index.depth,
      ChainInCache (MerkleOracle.model enc dummy) (fun _ => ()) cache (digests.get index.toNodeIndex) digests.getRootValue index proof := by
  induction index with
  | ofLeaf => exact ⟨List.Vector.nil,by cases digests; rfl⟩
  | ofLeft index ih =>
      cases payloads with
      | internal left right =>
          cases digests with
          | internal root leftTree rightTree =>
              obtain ⟨proof,linked⟩ := ih left leftTree (fun entry member =>
                known entry (List.mem_append_left _ (List.mem_append_left _ member)))
              exact ⟨rightTree.getRootValue ::ᵥ proof,leftTree.getRootValue,
                known ⟨enc.node () (leftTree.getRootValue,rightTree.getRootValue),root⟩
                  (List.mem_append_right _ (List.mem_singleton_self _)),linked⟩
  | ofRight index ih =>
      cases payloads with
      | internal left right =>
          cases digests with
          | internal root leftTree rightTree =>
              obtain ⟨proof,linked⟩ := ih right rightTree (fun entry member =>
                known entry (List.mem_append_left _ (List.mem_append_right _ member)))
              exact ⟨leftTree.getRootValue ::ᵥ proof,rightTree.getRootValue,
                known ⟨enc.node () (leftTree.getRootValue,rightTree.getRootValue),root⟩
                  (List.mem_append_right _ (List.mem_singleton_self _)),linked⟩

/-- A hash observation of a truthful history is an entry of its projected cache. -/
theorem cached (world : World) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (input : Input) (digest : Digest) (member : Observation.hash input (List.ofFn digest) ∈ history) :
    (JointHashCache.project history).cache input = some digest := by
  have valid := JointHashCache.project_valid world history truthful
  have key : input ∈ (JointHashCache.project history).keys := by
    rw [JointHashCache.project_keys,List.mem_toFinset,JointHashCache.mem_hashInputs]
    exact ⟨_,member⟩
  obtain ⟨answer,known⟩ := (valid.1.mem_keys_iff input).mp key
  rw [known,valid.2 input answer known]
  exact congrArg some (List.ofFn_injective (truthful _ member))

/-- The payload frozen under a checkpoint of an honestly committed root, in a
truthful history containing the commitment, is the committed column, unless
the history is root-family `Bad`. The commitment may precede or follow the
checkpoint. -/
theorem payload_or_bad (dummy : Digest) (world : World) (history : List Observation)
    (truthful : ObservationReplay.Agrees world history) (tag : Tag)
    (checkpoint : Checkpoint Input Digest (MerklePayloadCheckpoints.configuration shape) tag)
    (recorded : ⟨tag,checkpoint⟩ ∈ (reconstructed dummy history).checkpoints.checkpoints)
    (payload : Fin (2^height tag) → Row) (root : checkpoint.root = commitment world payload)
    (hashed : Hashed world history payload) (position : Fin (2^height tag)) :
    MerkleAvailability.payloadAt encoding dummy checkpoint.cumulativeLog checkpoint.root
        (SkeletonLeafIndex.perfectEquiv (height tag) position) = some (payload position) ∨
      NativeRootFamilyLifetime.Bad dummy history := by
  by_cases recovered : MerkleAvailability.payloadAt encoding dummy checkpoint.cumulativeLog checkpoint.root
      (SkeletonLeafIndex.perfectEquiv (height tag) position) = some (payload position)
  · exact Or.inl recovered
  right
  have known : ∀ entry ∈ HonestMerkleTranscript.queries encoding (leaves payload) (labels world payload),
      (reconstructed dummy history).hash.cache entry.1 = some entry.2 := by
    intro entry member
    rw [NativeGoldBatchFamilyAvailability.reconstructed_hash]
    exact cached world history truthful entry.1 entry.2 (hashed entry member)
  obtain ⟨proof,linked⟩ := chain encoding dummy (leaves payload) (labels world payload) _ known
    (SkeletonLeafIndex.perfectEquiv (height tag) position)
  have leaf := known _ (HonestMerkleTranscript.leaf_query encoding (leaves payload) (labels world payload)
    (SkeletonLeafIndex.perfectEquiv (height tag) position))
  have value : (leaves payload).get (SkeletonLeafIndex.perfectEquiv (height tag) position) = payload position := by
    simp only [leaves,LeafData.get_ofFun,Equiv.symm_apply_apply]
  rw [value] at leaf
  have different : CheckpointAvailability.Disagreement encoding dummy shape (reconstructed dummy history) :=
    ⟨tag,checkpoint,recorded,SkeletonLeafIndex.perfectEquiv (height tag) position,proof,_,payload position,
      by rw [root]; exact linked,leaf,recovered⟩
  have decisions : instDecidableEqDigest = (fun first second : Digest => Fintype.decidablePiFintype first second) :=
    Subsingleton.elim _ _
  rw [decisions] at different
  exact NativeRootFamilyAudit.disagreement_implies_bad dummy world history truthful different

/-- Field values of the column payloads of the block-encoded `table`: row
`left*width+lane`, component `component`, as read by the native column check. -/
def Encodes (parameters : Parameters Stored)
    (table : Fin (2^parameters.leftVariables.val) → Fin parameters.code.messageLength.val → Fin parameters.width.val → Goldilocks)
    (payload : Fin (2^logSize parameters.code) → Row) : Prop :=
  ∀ (primitive : IsPrimitiveRoot (goldValue parameters.code.domainRoot) (2^(logSize parameters.code+1)))
    (position : Fin (2^logSize parameters.code)) (left : Fin (2^parameters.leftVariables.val))
    (lane : Fin parameters.width.val) (component : Fin parameters.code.blockWidth.val),
    NativeGoldColumnChecks.view (payload position).val
        ((left.val*parameters.width.val+lane.val)*parameters.code.blockWidth.val+component.val) =
      BlockEncoder.encode (NTTButterfly.domain (logSize parameters.code) (goldValue parameters.code.domainRoot) primitive)
        (RowLayout.padded (m := parameters.code.messageBlocks.val) (b := parameters.code.blockWidth.val)
          (fun index => table left index lane)) position component

/-- `root` is the honest commitment, in `world` and observed in `history`, of
a table whose flat reading is the transform of the two polynomial `rows`. -/
def KeyCommitment (parameters : Parameters Stored) (psi : Goldilocks) (world : World) (history : List Observation)
    (rows : Cipher goldilocksModulus (2^10)) (root : Digest) : Prop :=
  ∃ (table : Fin (2^parameters.leftVariables.val) → Fin parameters.code.messageLength.val → Fin parameters.width.val → Goldilocks)
    (payload : Fin (2^logSize parameters.code) → Row),
    (∀ length : parameters.code.messageLength.val = 2^(parameters.numVariables.val-parameters.leftVariables.val),
      halves (2^10) (QueryRectangularNativeMeaning.source parameters
        (parameters.numVariables.val-parameters.leftVariables.val) length table) =
        fun half => BlindRotationNTT.transform 10 psi (rows half)) ∧
    Encodes parameters table payload ∧ root = commitment world payload ∧ Hashed world history payload

/-- The key part of the setup decoding: root number `level` of the switching
key is the honest commitment of the transformed reference key row `level`. -/
def switchingCommitted (parameters : Parameters Stored) (psi : Goldilocks) (world : World) (history : List Observation)
    (fields : Public) (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13) : Prop :=
  ∀ level : Fin 13, ∃ root, fields.switchingRoots.val[level.val]? = some root ∧
    KeyCommitment parameters psi world history (key.switching level) root

/-- Honest-setup decoding: the statement fields as in `statementDecoding`,
and the switching-key roots honestly committed in this world and history.
`parameters` is the key parameter object and `psi` the NTT root of size 1024. -/
def SetupDecoding (parameters : Parameters Stored) (psi : Goldilocks) (world : World) (history : List Observation) : Decoding :=
  statementDecoding (switchingCommitted parameters psi world history)

theorem keyCommitment_mono (parameters : Parameters Stored) (psi : Goldilocks) (world : World) (history later : List Observation)
    (included : history ⊆ later) (rows : Cipher goldilocksModulus (2^10)) (root : Digest)
    (committed : KeyCommitment parameters psi world history rows root) :
    KeyCommitment parameters psi world later rows root := by
  obtain ⟨table,payload,reading,encoded,same,hashed⟩ := committed
  exact ⟨table,payload,reading,encoded,same,hashed_mono world history later included payload hashed⟩

theorem keyCommitment_replay (parameters : Parameters Stored) (psi : Goldilocks) (world other : World) (history : List Observation)
    (agrees : ObservationReplay.Agrees other history) (rows : Cipher goldilocksModulus (2^10)) (root : Digest)
    (committed : KeyCommitment parameters psi world history rows root) :
    KeyCommitment parameters psi other history rows root := by
  obtain ⟨table,payload,reading,encoded,same,hashed⟩ := committed
  have moved := hashed_replay world other history agrees payload hashed
  exact ⟨table,payload,reading,encoded,same.trans moved.1.symm,moved.2⟩

/-- The decoding is fixed by any world agreeing with the history. -/
theorem setupDecoding_replay (parameters : Parameters Stored) (psi : Goldilocks) (world other : World) (history : List Observation)
    (agrees : ObservationReplay.Agrees other history) (fields : Public) (reference : Reference)
    (decoded : SetupDecoding parameters psi world history fields reference) :
    SetupDecoding parameters psi other history fields reference := by
  obtain ⟨stride,input,key⟩ := decoded
  refine ⟨stride,input,fun level => ?_⟩
  obtain ⟨root,found,committed⟩ := key level
  exact ⟨root,found,keyCommitment_replay parameters psi world other history agrees _ root committed⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetup
