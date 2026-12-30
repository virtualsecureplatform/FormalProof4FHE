module
public import FormalProof4FHE.HasteBoots.HayateSwitchForest

@[expose] public section
/-! Fixed upper bounds for all digests referenced by a single frame.
The decoder can treat any 64-byte payload as a possible root and a
possible weight digest. No promise of a well-formed chain is needed. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
abbrev Bytes := InputIndexedOracle.Input

def fromBytes (xs : Bytes) : Digest := Function.invFun List.ofFn xs

theorem fromBytes_ofFn (d : Digest) : fromBytes (List.ofFn d) = d :=
  Function.leftInverse_invFun (List.ofFn_injective) _

def digests (xs : Bytes) : Finset Digest :=
  if h : ∃ ds : List Digest, ds.length ≤ 2^18 ∧ ∃ k, xs = header k ++ payload ds then
    h.choose.toFinset else ∅

theorem digests_bound (xs : Bytes) : (digests xs).card ≤ 2^18 := by
  unfold digests
  split
  · rename_i h
    exact (List.toFinset_card_le _).trans h.choose_spec.1
  · simp

theorem digest_mem {ds : List Digest} (k : ℕ) (cap : ds.length ≤ 2^18)
    {d : Digest} (mem : d ∈ ds) : d ∈ digests (header k ++ payload ds) := by
  have h : ∃ us : List Digest, us.length ≤ 2^18 ∧ ∃ n, header k ++ payload ds = header n ++ payload us :=
    ⟨ds,cap,k,rfl⟩
  obtain ⟨n,eq⟩ := h.choose_spec.2
  have same := NativeRootMessage.payload_injective
    (List.append_inj eq (by simp [header,TranscriptFrame.littleEndian_length])).2
  rw [digests,dite_eq_left h, List.mem_toFinset,← same]
  exact mem

def parts (d : Digest) : Scope (2^18+1) :=
  Scope.follow d fun xs => Scope.fixed (digests xs) (digests_bound xs)

def extra (x : Frame) : Scope (2^26) :=
  let r := fromBytes x.data
  ((forest r).join (parts r)).widen (by decide)


theorem has_tree {s : Finset Digest} {d : Digest} {tag : Byte}
    (keep : (extra ⟨tag,List.ofFn d⟩).keys old ⊆ s) : (forest d).keys old ⊆ s := by
  simp only [extra,fromBytes_ofFn] at keep
  exact subset_trans subset_union_left keep

theorem has_parts {s : Finset Digest} {d : Digest} {tag : Byte}
    (keep : (extra ⟨tag,List.ofFn d⟩).keys old ⊆ s) : (parts d).keys old ⊆ s := by
  simp only [extra,fromBytes_ofFn] at keep
  exact subset_trans subset_union_right keep

theorem chunks_short {A : Type} (xs : List A) : (Blocks.chunks 255 xs).length ≤ xs.length := by
  induction xs using (measure (List.length (α := A))).wf.induction with
  | h xs ih =>
    rw [Blocks.chunks]
    split
    · simp
    · rename_i h
      have p := List.length_pos_iff.mpr h
      have lt : (xs.drop 256).length < xs.length := by rw [List.length_drop]; omega
      exact Nat.succ_le_of_lt ((ih _ lt).trans_lt lt)

theorem parts_keep (b : Registry) (xs : List Sextic) {s : Finset Digest}
    (cap : xs.length ≤ 2^18) (seen : b.has (vector b.hash xs))
    (keep : (parts (b.hash (vector b.hash xs))).keys b.cache ⊆ s) :
    b.hash (vector b.hash xs) ∈ s ∧ ∀ u ∈ blocks xs, b.hash u ∈ s := by
  refine ⟨keep (Scope.inside _ _ _),?_⟩
  intro u hu
  apply keep
  refine Scope.next _ _ b.unique seen ?_
  apply digest_mem (ds := (blocks xs).map b.hash) xs.length _ (List.mem_map_of_mem hu)
  rw [List.length_map,blocks,Blocks.serial,List.length_mapIdx]
  exact (chunks_short _).trans cap
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
