module
public import FormalProof4FHE.HasteBoots.HayateSwitchWindow
public import FormalProof4FHE.HasteBoots.HayateSwitchHeader

@[expose] public section
/-! The restricted cache by itself determines the previous hash-chain states.
Even the hash function can be replaced by a lookup that defaults to zero
outside the retained records. -/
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
namespace Registry

variable {b : Registry} {role : Bool} {s : Finset Digest} {xs ys : List Frame}
def fromCache (rest : Bool → Bytes) (c : Cache) (free : ¬ Collision c) : Registry where
  hash x := (c x).getD 0
  rest := rest
  cache := c
  unique := free

def cut (b : Registry) (s : Finset Digest) :=
  fromCache b.rest (restrictTo b.cache s) (restricted_free s b.unique)

theorem retains {x : Bytes} (seen : b.has x) (mem : b.hash x ∈ s) :
    (b.cut s).hash x = b.hash x ∧ (b.cut s).has x := by
  have h : restrictTo b.cache s x = some (b.hash x) := restrict_iff.mpr ⟨seen,mem⟩
  have eq : (b.cut s).hash x = b.hash x := congrArg (fun o => Option.getD o 0) h
  exact ⟨eq,by rw [has,eq]; exact h⟩

theorem shorter {t : List Frame} {x : Frame} (h : t <+: xs ++ [x])
    (ne : t ≠ xs ++ [x]) : t <+: xs := by
  have lt := lt_of_le_of_ne h.length_le (fun e => ne (h.eq_of_length e))
  have len : t.length ≤ xs.length := by simpa [Nat.lt_succ_iff] using lt
  exact List.prefix_iff_eq_take.mpr ((List.prefix_iff_eq_take.mp h).trans
    (List.take_append_of_le_length len))

theorem Recorded.before (h : b.Recorded role xs) (pre : ys <+: xs) : b.Recorded role ys := by
  induction h with
  | start seen =>
    have : ys = [] := by simpa using pre
    exact this ▸ .start seen
  | @next xs old x last ih =>
    by_cases eq : ys = xs ++ [x]
    · subst ys
      exact .next old x last
    · exact ih (shorter pre eq)


theorem retains_chain (h : b.Recorded role xs) (keep : b.kept s role xs) :
    (b.cut s).run role xs = b.run role xs ∧ (b.cut s).Recorded role xs := by
  have last := keep.1 _ (List.prefix_refl _)
  induction h with
  | start seen =>
    have H := retains seen last
    exact ⟨H.1,.start H.2⟩
  | @next xs old x seen ih =>
    have k := kept_prefix keep (List.prefix_append xs [x])
    obtain ⟨prev,rec⟩ := ih k (k.1 _ (List.prefix_refl _))
    rw [run_next] at last
    obtain ⟨eq,ok⟩ := retains seen last
    refine ⟨by rw [run_next,run_next,prev,eq],.next rec x ?_⟩
    rw [prev]
    exact ok

theorem earlier_link (keep : b.kept s role xs)
    {pre : List Frame} {x : Frame} (first : pre ++ [x] <+: xs)
    (seen : b.has (chain (b.run role pre) x.tag x.data)) :
    (b.cut s).hash (chain (b.run role pre) x.tag x.data) =
      b.hash (chain (b.run role pre) x.tag x.data) ∧
      (b.cut s).has (chain (b.run role pre) x.tag x.data) := by
  have live := keep.1 _ first
  rw [run_next] at live
  exact retains seen live

end Registry

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
