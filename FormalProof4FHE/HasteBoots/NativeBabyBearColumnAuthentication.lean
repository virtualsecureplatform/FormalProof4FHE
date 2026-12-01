module

public import FormalProof4FHE.HasteBoots.NativeBabyBearWordCodec
public import FormalProof4FHE.HasteBoots.NativeGoldColumnAuthentication
public import FormalProof4FHE.HasteBoots.NativeRootFamilyHistory
public import FormalProof4FHE.HasteBoots.ParallelColumnAvailability

import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearColumnAuthentication

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (BabyWord)
open NativePrefixCodec (Codec usize vector product transport)
open NativeTranscript (Observation)
open OracleProgram (Program run)
open OracleSpec OracleComp

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

abbrev wordCodec := NativeBabyBearWordCodec.wordCodec

theorem word_rejects_out_of_range (word : NativeUsizeMessage.Usize) (suffix : Input)
    (outside : NativeFields.babyBearModulus ≤ word.val) :
    wordCodec.read (usize.encode word ++ suffix) = none :=
  NativeBabyBearWordCodec.word_rejects_out_of_range word suffix outside

abbrev Row := NativeBabyBearWordCodec.Row

abbrev rowCodec := NativeBabyBearWordCodec.rowCodec

theorem row_encode (row : Row) :
    rowCodec.encode row = NativeFieldWire.babyColumn row.val row.property := by
  simp [NativeBabyBearWordCodec.rowCodec, vector, NativeBabyBearWordCodec.wordCodec, NativeFieldWire.babyColumn,
    NativeIntegerPrefix.encodeVector, NativeIntegerPrefix.words, List.flatMap_map]
  rfl

structure Column where
  values : Row
  path : NativePrefixCodec.Vector Digest

def columnCodec : Codec Column :=
  transport (product rowCodec (vector NativeByteCodec.digest))
    ⟨fun pair => ⟨pair.1, pair.2⟩, fun column => (column.values, column.path),
      fun _ => rfl, fun _ => rfl⟩

def encoding : MerkleOracle.Encoding Input Digest Row where
  leaf _ values := NativeFieldWire.columnDomain ++ rowCodec.encode values
  node _ := fun pair => NativeGoldColumnAuthentication.nodeInput pair.1 pair.2
  leaf_injective _ := by
    intro left right same
    exact rowCodec.encode_injective (List.append_cancel_left same)
  node_injective _ := (product NativeByteCodec.digest NativeByteCodec.digest).encode_injective

private theorem map_inverse {A B : Type} (first : A → B) (second : B → A)
    (inverse : Function.LeftInverse second first) (values : List A) :
    (values.map first).map second = values := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp only [List.map_cons, inverse value, ih]

open NativeFieldRepresentation (babyOfValue babyValue babyOfValue_value babyValue_ofValue) in
/-- Interpret a matrix payload as field elements. The mathematical list
type also has oversized values, which are encoded outside native byte inputs. -/
noncomputable def fieldLeaf (values : List NativeFields.BabyBear) : Input :=
  if fits : values.length < 2 ^ 64 then
    encoding.leaf () ⟨values.map babyOfValue, by simpa only [List.length_map] using fits⟩
  else
    0 :: List.replicate (2 ^ 64 + Encodable.encode (values.map ZMod.val)) 0

open NativeFieldRepresentation (babyOfValue babyValue babyValue_ofValue) in
theorem fieldLeaf_injective : Function.Injective fieldLeaf := by
  intro left right same
  have domain : NativeFieldWire.columnDomain.head? = some (72 : InputIndexedOracle.Byte) := by
    unfold NativeFieldWire.columnDomain NativeTranscript.utf8
    decide +kernel
  unfold fieldLeaf at same
  split at same
  next leftFits =>
    split at same
    next rightFits =>
      have rows := congrArg Subtype.val (encoding.leaf_injective () same)
      have decoded := congrArg (List.map babyValue) rows
      exact (map_inverse babyOfValue babyValue babyValue_ofValue left).symm.trans
        (decoded.trans (map_inverse babyOfValue babyValue babyValue_ofValue right))
    next _ =>
      have first := congrArg (fun bytes : Input => bytes.head?) same
      simp [encoding, List.head?_append, domain] at first
  next _ =>
    split at same
    next rightFits =>
      have first := congrArg (fun bytes : Input => bytes.head?) same
      simp [encoding, List.head?_append, domain] at first
    next _ =>
      have lengths := congrArg List.length same
      simp only [List.length_cons, List.length_replicate, Nat.add_right_cancel_iff] at lengths
      have codes : Encodable.encode (left.map ZMod.val) = Encodable.encode (right.map ZMod.val) :=
        Nat.add_left_cancel lengths
      exact (List.map_injective_iff.mpr (ZMod.val_injective NativeFields.babyBearModulus)) (Encodable.encode_injective codes)

/-- The node bytes are unchanged when the leaves are interpreted as field values. -/
noncomputable def fieldEncoding : MerkleOracle.Encoding Input Digest (List NativeFields.BabyBear) where
  leaf _ := fieldLeaf
  node := encoding.node
  leaf_injective _ := fieldLeaf_injective
  node_injective := encoding.node_injective

open NativeFieldRepresentation (babyOfValue babyValue babyOfValue_value babyValue_ofValue) in
private theorem listLength_le_encode {A : Type} [Encodable A] (values : List A) :
    values.length ≤ Encodable.encode values := by
  induction values with
  | nil => exact Nat.zero_le _
  | cons value rest ih =>
    rw [List.length_cons, Encodable.encode_list_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair _ _))

private theorem listEncode_lower_bound {A : Type} [Encodable A] (base steps : ℕ)
    (values : List A) (length : base + steps ≤ values.length) :
    base ^ (2 ^ steps) ≤ Encodable.encode values := by
  induction steps generalizing values with
  | zero =>
    have lower := listLength_le_encode values
    simpa only [Nat.add_zero, pow_zero, pow_one] using length.trans lower
  | succ steps ih =>
    cases values with
    | nil =>
      simp only [List.length_nil] at length
      omega
    | cons value rest =>
      rw [List.length_cons, Nat.add_succ] at length
      have tail := ih rest (Nat.le_of_succ_le_succ length)
      have square : (Encodable.encode rest) ^ 2 ≤ Nat.pair (Encodable.encode value) (Encodable.encode rest) :=
        ((Nat.pow_le_pow_left (le_max_right _ _) 2).trans (Nat.le_add_right _ _)).trans
          (Nat.max_sq_add_min_le_pair _ _)
      rw [Encodable.encode_list_cons, pow_succ (2 : ℕ), pow_mul]
      exact (Nat.pow_le_pow_left tail 2).trans (square.trans (Nat.le_succ _))

open NativeFieldRepresentation (babyOfValue babyValue babyValue_ofValue babyOfValue_value) in
/-- Even inputs of length (2^{256}) are shorter than the overflow representation of a field row. -/
theorem fieldEncoding_leaf_iff_of_inputCap (input : Input) (bounded : input.length ≤ 2 ^ 256)
    (values : List NativeFields.BabyBear) :
    fieldEncoding.leaf () values = input ↔
      ∃ payload : Row, encoding.leaf () payload = input ∧ payload.val.map babyValue = values := by
  constructor
  · intro encoded
    change fieldLeaf values = input at encoded
    unfold fieldLeaf at encoded
    split at encoded
    next fits =>
      refine ⟨⟨values.map babyOfValue, by simpa only [List.length_map] using fits⟩, encoded, ?_⟩
      exact map_inverse babyOfValue babyValue babyValue_ofValue values
    next overflow =>
      have length := congrArg List.length encoded
      simp only [List.length_cons, List.length_replicate] at length
      have large : 2 ^ 63 + 3 ≤ (values.map ZMod.val).length := by
        rw [List.length_map]
        omega
      have encode := listEncode_lower_bound (2 ^ 63) 3 (values.map ZMod.val) large
      have smaller : (2 : ℕ) ^ 256 < (2 ^ 63) ^ (2 ^ 3) := by decide
      have tooLarge := smaller.trans_le encode
      omega
  · rintro ⟨payload, encoded, rfl⟩
    change fieldLeaf (payload.val.map babyValue) = input
    simp only [fieldLeaf, List.length_map, dite_eq_left payload.property,
      map_inverse babyValue babyOfValue babyOfValue_value]
    exact encoded

open NativeFieldRepresentation (babyValue) in
theorem fieldEncoding_leaf_iff (input : Input) (bounded : input.length < 2 ^ 64)
    (values : List NativeFields.BabyBear) :
    fieldEncoding.leaf () values = input ↔
      ∃ payload : Row, encoding.leaf () payload = input ∧ payload.val.map babyValue = values :=
  fieldEncoding_leaf_iff_of_inputCap input (bounded.le.trans (show (2 : ℕ) ^ 64 ≤ 2 ^ 256 by decide)) values

theorem leaf_input (cfg : Unit) (row : Row) :
    encoding.leaf cfg row = NativeFieldWire.babyColumnInput row.val row.property := by
  change NativeFieldWire.columnDomain ++ rowCodec.encode row = _
  rw [row_encode]
  rfl

def verify (height index : ℕ) (root : Digest) (column : Column) : Program Bool :=
  match NativeGoldColumnAuthentication.decodePath height column.path.val with
  | none => .pure false
  | some (leaf, siblings) => NativeHashOracleBridge.compile
      (NativeMerkleVerifier.verifyPayload encoding height index column.values leaf root siblings)

/-- Accepted BabyBear columns replay in any truthful history containing
the actual column authentication log, including interleaved histories. -/
theorem verify_replay_in_history (height index : ℕ) (root : Digest) (column : Column)
    (world : World) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (verify height index root column) world).run.2.Sublist history)
    (accepted : (run (verify height index root column) world).run.1 = true) :
    ∃ leaf siblings, column.path.val = leaf :: siblings.toList ∧
      simulateQ (JointHashCache.project history).cache.toPartialImpl
        (NativeMerkleVerifier.verifyPayload encoding height index column.values leaf root siblings) = some true := by
  cases decoded : NativeGoldColumnAuthentication.decodePath height column.path.val with
  | none =>
    simp only [verify, decoded, run, CanonicalTranscriptSampler.run_pure] at accepted
    contradiction
  | some pair =>
    obtain ⟨leaf, siblings⟩ := pair
    refine ⟨leaf, siblings, NativeGoldColumnAuthentication.decodePath_spec _ _ _ _ decoded, ?_⟩
    simp only [verify, decoded, NativeHashOracleBridge.run_compile] at accepted observed
    rw [← accepted]
    apply NativeHashOracleBridge.replay_of_known
    intro input digest member
    exact NativeHashOracleBridge.cache_known world history truthful input digest (observed.subset member)

theorem verify_accepted_replay (height index : ℕ) (root : Digest) (column : Column)
    (world : World) (earlier : List Observation) (past : ObservationReplay.Agrees world earlier)
    (accepted : (run (verify height index root column) world).run.1 = true) :
    ∃ leaf siblings, column.path.val = leaf :: siblings.toList ∧
      simulateQ (JointHashCache.project (earlier ++ (run (verify height index root column) world).run.2)).cache.toPartialImpl
        (NativeMerkleVerifier.verifyPayload encoding height index column.values leaf root siblings) = some true := by
  apply verify_replay_in_history height index root column world _ _ (List.sublist_append_right _ _) accepted
  exact (ObservationReplay.agrees_append world _ _).mpr ⟨past, (OracleProgram.run_replay _).truthful world⟩

open NativeMerkleShapeFamily (Height shape)
open BinaryTree MerkleTreeMultiExtractability

theorem accepted_payload_at_recorded_checkpoint (dummy context root : Digest)
    (height : Height) (position : Fin (2 ^ height.val)) (column : Column)
    (world : World) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (verify height.val position.val root column) world).run.2.Sublist history)
    (accepted : (run (verify height.val position.val root column) world).run.1 = true)
    (log : MerkleTreeExtractor.QueryLog Input Digest)
    (recorded : ⟨(context, height), ⟨root, log⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct encoding dummy history).2.checkpoints.checkpoints)
    (safe : ¬CheckpointAvailability.Disagreement encoding dummy shape
      (NativeRootFamilyHistory.reconstruct encoding dummy history).2) :
    MerkleAvailability.payloadAt encoding dummy log root
      (SkeletonLeafIndex.perfectEquiv height.val position) = some column.values := by
  obtain ⟨leaf, siblings, _, replay⟩ := verify_replay_in_history height.val position.val root column
    world history truthful observed accepted
  let state := (NativeRootFamilyHistory.reconstruct encoding dummy history).2
  have cache : state.hash = JointHashCache.project history := by
    unfold state NativeRootFamilyHistory.reconstruct
    rw [NativeRootFamilyState.fold_hash]
    rfl
  have authenticated := CachedVerifierReplay.payload_of_partial_acceptance encoding dummy
    height.val position.val column.values leaf root siblings (JointHashCache.project history).cache replay
  by_contra different
  apply safe
  rw [← cache] at authenticated
  exact ⟨(context, height), ⟨root, log⟩, recorded,
    SkeletonLeafIndex.perfectEquiv height.val position,
    NativeMerklePath.typedProof height.val position.val siblings, leaf, column.values,
    authenticated.2, authenticated.1, different⟩

/-- A positive root-bearing read produces a checkpoint for the accepted
BabyBear column. In the absence of a root-wide disagreement, the column is
the exact payload extracted at that checkpoint. -/
theorem accepted_payload_at_snapshot (dummy context root : Digest)
    (height : Height) (position : Fin (2 ^ height.val)) (column : Column)
    (world : World) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (verify height.val position.val root column) world).run.2.Sublist history)
    (accepted : (run (verify height.val position.val root column) world).run.1 = true)
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (read : Observation.output input offset values ∈ history)
    (mentioned : (context, root) ∈ NativeParentLedger.direct input)
    (safe : ¬CheckpointAvailability.Disagreement encoding dummy shape
      (NativeRootFamilyHistory.reconstruct encoding dummy history).2) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ⟨(context, height), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct encoding dummy history).2.checkpoints.checkpoints ∧
      MerkleAvailability.payloadAt encoding dummy log root
        (SkeletonLeafIndex.perfectEquiv height.val position) = some column.values := by
  obtain ⟨log, snapshots⟩ := NativeRootFamilyHistory.direct_snapshot encoding dummy history
    input offset values positive read (context, root) mentioned
  exact ⟨log, snapshots height, accepted_payload_at_recorded_checkpoint dummy context root
    height position column world history truthful observed accepted log (snapshots height) safe⟩

end FormalProof4FHE.HasteBoots.NativeBabyBearColumnAuthentication
