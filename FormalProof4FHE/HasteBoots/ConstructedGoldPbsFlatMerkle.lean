module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMerkleLayers
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsFlatMerkle
open NativeLookupRequestWire (Row)
open NativeRootMessage (Digest)
open InputIndexedOracle (World sha512)
open NativeGoldColumnAuthentication (leafInput nodeInput)
open ConstructedGoldPbsMerkleLayers (layer)
noncomputable section

/-- One pass over the adjacent child pairs in the current window. The
parent window follows the input window in the same allocation. -/
def writeParents (hash : Digest → Digest → Digest) (mem : ℕ → Digest) (base parents j : ℕ) : Digest :=
  let start := base + 2*parents
  if start ≤ j ∧ j < start+parents then
    let i := j-start
    hash (mem (base+2*i)) (mem (base+2*i+1))
  else mem j

/-- Descend through the native loop's remaining depths. -/
def build (hash : Digest → Digest → Digest) : ℕ → ℕ → (ℕ → Digest) → ℕ → Digest
  | 0, _, mem => mem
  | h+1, base, mem => build hash h (base+2^(h+1)) (writeParents hash mem base (2^h))

theorem write_at (hash : Digest → Digest → Digest) (mem : ℕ → Digest) (base count i : ℕ)
    (inside : i < count) :
    writeParents hash mem base count (base+2*count+i) = hash (mem (base+2*i)) (mem (base+2*i+1)) := by
  simp [writeParents,inside]

/-- Apply the parent callbacks in the supplied order. Each callback reads
the immutable input slice and writes its own slot in the output slice. -/
def scheduledWrites (hash : Digest → Digest → Digest) (src : ℕ → Digest)
    (base count : ℕ) (jobs : List ℕ) (dst : ℕ → Digest) : ℕ → Digest :=
  jobs.foldl (fun acc i j => if j = base + 2*count + i then
    hash (src (base+2*i)) (src (base+2*i+1)) else acc j) dst

private theorem scheduled_at (hash : Digest → Digest → Digest) (src dst : ℕ → Digest)
    (base count : ℕ) (jobs : List ℕ) (j : ℕ) :
    scheduledWrites hash src base count jobs dst j =
      if base+2*count ≤ j ∧ j-(base+2*count) ∈ jobs then
        let i := j-(base+2*count)
        hash (src (base+2*i)) (src (base+2*i+1))
      else dst j := by
  induction jobs generalizing dst with
  | nil => simp [scheduledWrites]
  | cons i jobs ih =>
    unfold scheduledWrites
    rw [List.foldl_cons]
    change scheduledWrites _ _ _ _ jobs _ j = _
    rw [ih]
    by_cases hit : j = base+2*count+i
    · subst j
      simp
    · have miss : base+2*count ≤ j → j-(base+2*count) ≠ i := by omega
      by_cases above : base+2*count ≤ j
      · simp [above, hit, miss above]
      · simp [above, hit]

/-- Every ordering that executes each parent callback once gives the flat
layer used by the commitment theorem, including all slots outside the layer. -/
theorem scheduled_layer (hash : Digest → Digest → Digest) (src : ℕ → Digest)
    (base count : ℕ) (jobs : List ℕ) (order : jobs.Perm (List.range count)) :
    scheduledWrites hash src base count jobs src = writeParents hash src base count := by
  funext j
  rw [scheduled_at]
  unfold writeParents
  simp only [order.mem_iff, List.mem_range]
  by_cases above : base+2*count ≤ j
  · have inside : j-(base+2*count) < count ↔ j < base+2*count+count := by omega
    simp [above, inside]
  · simp [above]

private theorem layer_step (hash : Digest → Digest → Digest) (f : ℕ → Digest) (h i : ℕ) :
    layer hash (fun j => hash (f (2*j)) (f (2*j+1))) h i = layer hash f (h+1) i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [layer,ih]

/-- For every height, the last slot is the root computed from the initial
leaf prefix. Contents of all uninitialized parent slots are arbitrary. -/
theorem build_last (hash : Digest → Digest → Digest) (h base : ℕ) (mem leaf : ℕ → Digest)
    (atLeaf : ∀ i, i < 2^h → mem (base+i) = leaf i) :
    build hash h base mem (base + (2^(h+1)-2)) = layer hash leaf h 0 := by
  induction h generalizing base mem leaf with
  | zero => simpa [build,layer] using atLeaf 0 (by decide)
  | succ h ih =>
    let next := base + 2^(h+1)
    let after := writeParents hash mem base (2^h)
    let pair := fun j => hash (leaf (2*j)) (leaf (2*j+1))
    have current (i : ℕ) (inside : i < 2^h) : after (next+i) = pair i := by
      unfold after next pair
      rw [show 2^(h+1) = 2*2^h by rw [pow_succ,Nat.mul_comm],write_at _ _ _ _ _ inside,
        atLeaf _ (by rw [pow_succ]; omega),Nat.add_assoc base,atLeaf _ (by rw [pow_succ]; omega)]
    have len : 0 < 2^h := Nat.two_pow_pos _
    have addr : base + (2^(h+1+1)-2) = next + (2^(h+1)-2) := by
      unfold next
      simp only [pow_succ]
      omega
    rw [addr,build,ih next after pair current,layer_step]

/-- Root correspondence for the flat builder, including a one-leaf tree. -/
theorem commitment (w : World) {h : ℕ} (payload : Fin (2^h) → Row) (mem : ℕ → Digest)
    (leaves : ∀ i : Fin (2^h), mem i = sha512 w (leafInput (payload i))) :
    build (fun l r => sha512 w (nodeInput l r)) h 0 mem (2^(h+1)-2) =
      ConstructedGoldPbsSetup.commitment w payload := by
  simpa only [Nat.zero_add] using (build_last _ h 0 mem mem (by simp)).trans
    (ConstructedGoldPbsMerkleLayers.root_eq w payload mem leaves)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsFlatMerkle
