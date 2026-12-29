module
public import FormalProof4FHE.HasteBoots.HayateDeferredSum

@[expose] public section
/-!
# Zero padding across stages of different lengths

Only the longest query list fixes the common dimension. Extra
coordinates in a shorter stage are absent from both the supplied
claim vector and its matrix evaluation.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredPadding

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


open HayateMessageBytes (tuple extension)
open HayatePayload (Stream child parent fields atSlot get found collect collected prefixed ordinal)
open HayateMessageRead (Supplied supplied both both_eq pair_eq whenReady ready mask masked slots)
open NativeByteCodec (digest)
open NativeRootMessage (Digest)
open WhirProofBytes (index Vec Index)
open NativePrefixCodec (vector)
open HayateOpeningScript (Replies)
open HayateBatchFold (Requests)
open HayateBatchScript (Batch bill)
open HayateBatchPrefix (visible)
open HayateStageMessages (published)
open HayateWhirMessages (atTime)
open HayateReadRows (Plan)
open HayateReadBatch (stage)
open HayateStagePrefix (Size)
open HayateOpeningMessages (lift plain)
open HayateAnnouncements (Body Lift Plain)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirEnvelope (optional)
open HayateBase (up)
open HayateAtomic (F)

open HayateDeferredBytes (Question Questions Tables Evaluations Transforms)
open HayateMatrix (Point Table)
open WhirSharedSumcheck (dot)
open WhirAuxLinear (combine)
open Finset
open HayateDeferredWeights (coefficient)
variable {r : ℕ}
open HayateReadOpening (Entry)

open HayateDeferredOrder (Column Stage Stages)
open HayateDeferredBytes (Layout)
open HayateDeferredWeights (point)
variable {p : Plan r}
open HayateDeferredSum (localValue)

theorem maximum (n : ℕ) (l : List ℕ) (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    exact le_max_of_le_right (ih h)

theorem covered (v : Stages p) (s : Fin v.length) :
    v[s.val].queries.length ≤ v.qmax :=
  maximum _ _ (List.mem_map_of_mem (List.getElem_mem s.isLt))

theorem zeros (v : ℕ → K) (γ : K) {k n : ℕ} (le : k ≤ n)
    (stop : ∀ i, k ≤ i → v i = 0) :
    combine (fun i : Fin n => v i.val) γ = combine (fun i : Fin k => v i.val) γ := by
  unfold combine
  rw [Fin.sum_univ_eq_sum_range (fun i => γ^i * v i) n,
    Fin.sum_univ_eq_sum_range (fun i => γ^i * v i) k]
  symm
  exact sum_subset (range_mono le) (fun i _ hi => by
    rw [stop i (by simp only [mem_range] at hi; omega),mul_zero])

def Sized (s : Stage p) :=
  ∀ j : Fin s.columns.length, s.columns[j.val].values.length = s.queries.length

theorem missing (s : Stage p) (sizes : Sized s) (k : Fin s.numRows) (i : ℕ)
    (stop : s.queries.length*8 ≤ i) : s.value k i = 0 := by
  have len := sizes (s.locate k).1
  simp only [Stage.value,Stage.cellValue,List.getElem?_eq_none
    (show s.columns[(s.locate k).1.val].values.length ≤ i/8 by omega)]
  simp [baseValue]

theorem shorter (v : Stages p) (s : Fin v.length) (sizes : Sized v[s.val])
    (k : Fin (v.heights s)) (γ : K) :
    localValue v[s.val] v.qmax k γ = localValue v[s.val] v[s.val].queries.length k γ :=
  zeros _ _ (Nat.mul_le_mul_right 8 (covered v s)) (missing _ sizes k)

theorem weight (v : Stages p) (s : Fin v.length) (d : ℕ) (γ : K) (x : ℕ) :
    (v.request d).compressed γ s x =
      combine (fun i : Fin (v[s.val].queries.length * 8) => v[s.val].weight d i.val x) γ := by
  refine zeros (fun i => v[s.val].weight d i x) _ (Nat.mul_le_mul_right 8 (covered v s)) ?_
  intro i h
  rw [Stage.weight,List.getElem?_eq_none (by omega)]

theorem fits (v : Stages p) (ok : ∀ s ∈ v, s.queries.length < 2^64) : v.qmax < 2^64 := by
  induction v with
  | nil => simp [Stages.qmax]
  | cons s v ih =>
    have a := ok s (List.mem_cons_self)
    have b := ih (fun t ht => ok _ (List.mem_cons_of_mem _ ht))
    simpa only [Stages.qmax,List.map_cons,List.foldr_cons,max_lt_iff] using And.intro a b

end
end FormalProof4FHE.HasteBoots.HayateDeferredPadding
