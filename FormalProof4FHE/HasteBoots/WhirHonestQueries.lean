module
public import FormalProof4FHE.HasteBoots.WhirHonestTree

@[expose] public section
/-! Real query draws give valid nonempty index lists even when some
positions repeat. The extension opening stores only the selected blocks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueries
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open NativeIndexRequest (distinct ordered)
open WhirHonestSiblings (Shape)
open WhirHonestTree (root proof verified)
open WhirGroundQueries (answer)
open WhirProofRounds (Opening Queries draw exchange authenticate values)
open WhirMultiProof (Quartic ext)
open WhirForkExecution (Passed)
noncomputable section

private theorem strict (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·)) (nd : xs.Nodup) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨h,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    exact List.pairwise_cons.mpr ⟨fun j hj => lt_of_le_of_ne (h j hj) (fun e => ne (e ▸ hj)),
      ih tail rest⟩

theorem positions {bits count : ℕ} (size : bits ≤ 32) (pos : 0 < count) (bytes : Input) :
    Shape bits (ordered (2^bits) count bytes).mergeSort.dedup := by
  let xs := ordered (2^bits) count bytes
  change Shape bits (xs.mergeSort.dedup)
  rw [← NativeIndexRequest.distinct_eq_mergeSort]
  refine ⟨size,?_,strict _ (NativeIndexRequest.distinct_sorted xs)
    (NativeIndexRequest.distinct_nodup xs),?_⟩
  · have len : 0 < xs.length := by rw [NativeIndexRequest.ordered_length]; exact pos
    have mem := (NativeIndexRequest.mem_distinct xs xs[0]).mpr (List.getElem_mem len)
    intro eq
    rw [eq] at mem
    contradiction
  · intro i hi
    have power : NativeScalarQueryShape.powerOfTwo (2^bits) = true := by
      rw [NativeScalarQueryShape.powerOfTwo_iff]
      exact (show ∀ n : ℕ, (2^n : ℕ).isPowerOfTwo from by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo ih) bits
    exact NativeIndexRequest.ordered_bounded _ count bytes power i
      ((NativeIndexRequest.mem_distinct xs i).mp hi)

variable {w : World} {log : List Observation} {bits count g : ℕ}

theorem drawn {tr : Transcript} {nonce : WhirJointQueries.Nonce} {q : Queries}
    (size : bits ≤ 32) (pos : 0 < count) (h : Passed w log (draw tr nonce g bits count) q) :
    Shape bits q.unique := by
  rw [Queries.unique,(WhirProofRounds.drawn h).2.2.2.1]
  exact positions size pos _

theorem exchanged {pr : Digest} {round fuel : ℕ} {msg : WhirProofRounds.Message}
    {pre : Input} {out : WhirProofRounds.Reply} (size : bits ≤ 32) (pos : 0 < count)
    (h : Passed w log (exchange pr round fuel bits count g msg pre) out) :
    Shape bits out.queries.unique := by
  obtain ⟨_,_,h1⟩ := WhirForkExecution.split h
  obtain ⟨_,queries,h2⟩ := WhirForkExecution.split h1
  obtain ⟨_,_,h3⟩ := WhirForkExecution.split h2
  rw [← WhirForkExecution.returned h3]
  exact drawn size pos queries

theorem lookup {P : Type} (f : ℕ → P) (fallback : P) {js : List ℕ}
    (ok : Shape bits js) {i : ℕ} (mem : i ∈ js) :
    (js.map f)[js.idxOf i]?.getD fallback = f i := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  have nd : js.Nodup := ok.2.2.1.imp (fun e => Nat.ne_of_lt e)
  simp [List.get_eq_getElem,nd.idxOf_getElem j,j.isLt]

variable {k : ℕ} (world : World) (ctx : Digest) (round depth : ℕ)
    (data : ℕ → Fin (2^k) → Quartic)

def opening (js : List ℕ) : Opening k :=
  ⟨js.map data,proof world (fun i => ext ctx round i) data depth js⟩

theorem accepted (js : List ℕ) (ok : Shape depth js) :
    answer (authenticate ctx (root world (fun i => ext ctx round i) data depth)
      round depth js (opening world ctx round depth data js)) world = some () := by
  rw [authenticate,WhirHonestPrepare.ensure_iff]
  exact ⟨List.length_map ..,verified _ _ _ _ _ ok _ (fun _ h => lookup data 0 ok h)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestQueries
