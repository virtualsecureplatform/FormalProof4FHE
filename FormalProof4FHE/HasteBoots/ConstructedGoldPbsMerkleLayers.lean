module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMerkleLayers
open BinaryTree
open NativeLookupRequestWire (Row)
open NativeRootMessage (Digest)
open NativeGoldColumnAuthentication (encoding leafInput nodeInput)
open InputIndexedOracle (World sha512)
noncomputable section

/-- Horizontal indices of adjacent children as paired by the native level builder. -/
def layer (hash : Digest → Digest → Digest) (leaf : ℕ → Digest) : ℕ → ℕ → Digest
  | 0, i => leaf i
  | h+1, i => hash (layer hash leaf h (2*i)) (layer hash leaf h (2*i+1))

private theorem subtree (w : World) (leaf : ℕ → Digest) (h t : ℕ)
    (p : LeafData Row (.perfect h))
    (atLeaf : ∀ i, leaf (i.natIndex t) = sha512 w (leafInput (p.get i))) :
    layer (fun l r => sha512 w (nodeInput l r)) leaf h t =
      (HonestMerkleTranscript.tree encoding (sha512 w) p).getRootValue := by
  induction h generalizing t with
  | zero =>
    cases p with
    | leaf v => exact atLeaf .ofLeaf
  | succ h ih =>
    cases p with
    | internal l r =>
      change sha512 w (nodeInput _ _) = sha512 w (nodeInput _ _)
      rw [ih (2*t) l (fun i => atLeaf (.ofLeft i)),ih (2*t+1) r (fun i => atLeaf (.ofRight i))]
      rfl

private theorem subtree_observed (w : World) (history : List NativeTranscript.Observation)
    (leaf : ℕ → Digest) (n h t : ℕ) (p : LeafData Row (.perfect h))
    (fits : (t+1)*2^h ≤ n)
    (atLeaf : ∀ i, leaf (i.natIndex t) = sha512 w (leafInput (p.get i)))
    (seenLeaf : ∀ i, NativeTranscript.Observation.hash (leafInput (p.get i))
      (List.ofFn (sha512 w (leafInput (p.get i)))) ∈ history)
    (seenNode : ∀ k i, (i+1)*2^(k+1) ≤ n →
      let children := layer (fun l r => sha512 w (nodeInput l r)) leaf k
      let input := nodeInput (children (2*i)) (children (2*i+1))
      NativeTranscript.Observation.hash input (List.ofFn (sha512 w input)) ∈ history) :
    ∀ q ∈ HonestMerkleTranscript.queries encoding p (HonestMerkleTranscript.tree encoding (sha512 w) p),
      NativeTranscript.Observation.hash q.1 (List.ofFn q.2) ∈ history := by
  induction h generalizing t with
  | zero =>
    cases p with
    | leaf v =>
      intro q member
      simp only [HonestMerkleTranscript.tree,LeafData.map,populateUp,HonestMerkleTranscript.queries,
        List.mem_singleton] at member
      subst q
      exact seenLeaf .ofLeaf
  | succ h ih =>
    cases p with
    | internal l r =>
      have right : (2*t+1+1)*2^h = (t+1)*2^(h+1) := by rw [pow_succ]; ring
      have left := (Nat.mul_le_mul_right (2^h) (Nat.le_succ (2*t+1))).trans (right.le.trans fits)
      intro q member
      simp only [HonestMerkleTranscript.tree,LeafData.map,populateUp,HonestMerkleTranscript.queries,
        List.mem_append,List.mem_singleton] at member
      rcases member with (ml | mr) | parent
      · exact ih (2*t) l left (fun i => atLeaf (.ofLeft i)) (fun i => seenLeaf (.ofLeft i)) q ml
      · exact ih (2*t+1) r (right.le.trans fits) (fun i => atLeaf (.ofRight i))
          (fun i => seenLeaf (.ofRight i)) q mr
      · subst q
        have observed := seenNode h t fits
        dsimp only at observed
        rw [subtree w leaf h (2*t) l (fun i => atLeaf (.ofLeft i)),
          subtree w leaf h (2*t+1) r (fun i => atLeaf (.ofRight i))] at observed
        exact observed

/-- Leaf and layer callbacks supply the setup history in any execution order.
Repeated equal leaf inputs may use the same recorded observation. -/
theorem layers_hashed (w : World) (history : List NativeTranscript.Observation)
    {h : ℕ} (payload : Fin (2^h) → Row) (leaf : ℕ → Digest)
    (atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i)))
    (seenLeaf : ∀ i, NativeTranscript.Observation.hash (leafInput (payload i))
      (List.ofFn (sha512 w (leafInput (payload i)))) ∈ history)
    (seenNode : ∀ k i, (i+1)*2^(k+1) ≤ 2^h →
      let children := layer (fun l r => sha512 w (nodeInput l r)) leaf k
      let input := nodeInput (children (2*i)) (children (2*i+1))
      NativeTranscript.Observation.hash input (List.ofFn (sha512 w input)) ∈ history) :
    ConstructedGoldPbsSetup.Hashed w history payload := by
  apply subtree_observed w history leaf (2^h) h 0 (ConstructedGoldPbsSetup.leaves payload) (by simp)
  · intro i
    simpa [ConstructedGoldPbsSetup.leaves,SkeletonLeafIndex.perfectEquiv] using
      atLeaf ((SkeletonLeafIndex.perfectEquiv h).symm i)
  · intro i
    simpa [ConstructedGoldPbsSetup.leaves] using seenLeaf ((SkeletonLeafIndex.perfectEquiv h).symm i)
  · exact seenNode

/-- Parent observations in bottom-up layer order, with the callback order
supplied independently for each layer width. -/
def parentHistory (w : World) (leaf : ℕ → Digest) (h : ℕ) (jobs : ℕ → List ℕ) :
    List NativeTranscript.Observation :=
  (List.range h).flatMap fun k =>
    let children := layer (fun l r => sha512 w (nodeInput l r)) leaf k
    (jobs (2^h / 2^(k+1))).map fun i =>
      let input := nodeInput (children (2*i)) (children (2*i+1))
      .hash input (List.ofFn (sha512 w input))

/-- The bottom-up parent history supplies all required internal observations.
The caller only supplies the leaf history, allowing one observation to cover
arbitrarily many identical column preimages. -/
theorem scheduled_history_hashed (w : World) (leafHistory : List NativeTranscript.Observation)
    {h : ℕ} (payload : Fin (2^h) → Row) (leaf : ℕ → Digest) (jobs : ℕ → List ℕ)
    (covers : ∀ n, (jobs n).Perm (List.range n))
    (atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i)))
    (seenLeaf : ∀ i, NativeTranscript.Observation.hash (leafInput (payload i))
      (List.ofFn (sha512 w (leafInput (payload i)))) ∈ leafHistory) :
    ConstructedGoldPbsSetup.Hashed w (leafHistory ++ parentHistory w leaf h jobs) payload := by
  apply layers_hashed w _ payload leaf atLeaf (fun i => List.mem_append_left _ (seenLeaf i))
  intro k i bound
  have width : i+1 ≤ 2^h / 2^(k+1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr bound
  have smaller : 2^(k+1) ≤ 2^h :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)).trans bound
  have depth : k < h := by
    by_contra! bad
    have gt := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.lt_succ_of_le bad)
    omega
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_range.mpr depth, List.mem_map.mpr ⟨i, ?_, rfl⟩⟩
  exact (covers _).mem_iff.mpr (List.mem_range.mpr width)

/-- Only the actual leaf positions are needed to determine the commitment.
The result is independent of the order in which different parents run. -/
theorem root_eq (w : World) {h : ℕ} (payload : Fin (2^h) → Row) (leaf : ℕ → Digest)
    (leaves : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i))) :
    layer (fun l r => sha512 w (nodeInput l r)) leaf h 0 = ConstructedGoldPbsSetup.commitment w payload := by
  apply subtree w leaf h 0 (ConstructedGoldPbsSetup.leaves payload)
  intro i
  simpa [ConstructedGoldPbsSetup.leaves,SkeletonLeafIndex.perfectEquiv] using leaves ((SkeletonLeafIndex.perfectEquiv h).symm i)

/-- A completed array of layers needs the pair equation only for parents
that actually exist. A repeated leaf digest is allowed at any positions. -/
theorem completed_layers_root (w : World) {h : ℕ} (payload : Fin (2^h) → Row)
    (nodes : ℕ → ℕ → Digest)
    (leaves : ∀ i : Fin (2^h), nodes 0 i = sha512 w (leafInput (payload i)))
    (parents : ∀ k i, (i+1)*2^(k+1) ≤ 2^h →
      nodes (k+1) i = sha512 w (nodeInput (nodes k (2*i)) (nodes k (2*i+1)))) :
    nodes h 0 = ConstructedGoldPbsSetup.commitment w payload := by
  have agree (k i : ℕ) (bound : (i+1)*2^k ≤ 2^h) :
      nodes k i = layer (fun l r => sha512 w (nodeInput l r)) (nodes 0) k i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      have right : (2*i+1+1)*2^k = (i+1)*2^(k+1) := by rw [pow_succ]; ring
      have left := Nat.mul_le_mul_right (2^k) (Nat.le_succ (2*i+1))
      rw [parents k i bound,layer,ih _ (left.trans (right.le.trans bound)),ih _ (right.le.trans bound)]
  exact (agree h 0 (by simp)).trans (root_eq w payload (nodes 0) leaves)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMerkleLayers
