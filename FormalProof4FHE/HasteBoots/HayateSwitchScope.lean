module
public import FormalProof4FHE.HasteBoots.HayateSwitchChain
public import FormalProof4FHE.HasteBoots.HayateFollow

@[expose] public section
/-! Restricting a compressed cache to an adaptively selected set of digest
values. The choice remains unchanged when new records avoid that set.
The resulting cache is a bounded database probe. -/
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
def restrictTo (old : Cache) (s : Finset Digest) : Cache := fun x =>
  (old x).filter fun d => decide (d ∈ s)

theorem restrict_iff {x : Input} {d : Digest} {s : Finset Digest} :
    restrictTo old s x = some d ↔ old x = some d ∧ d ∈ s := by
  simp [restrictTo,Option.filter_eq_some_iff]

theorem subset_cache (old : Cache) (s : Finset Digest) : Extends (restrictTo old s) old :=
  fun _ _ h => (restrict_iff.mp h).1

theorem restricted_free (s : Finset Digest) (free : ¬Collision old) :
    ¬Collision (restrictTo old s) := by
  rintro ⟨x,y,d,ne,a,b⟩
  exact free ⟨x,y,d,ne,subset_cache _ _ _ _ a,subset_cache _ _ _ _ b⟩

theorem restricted_stable {s : Finset Digest} (le : Extends old final) (no : ¬ Adds old final s) :
    restrictTo old s = restrictTo final s := by
  funext x
  have h (d : Digest) : restrictTo old s x = some d ↔ restrictTo final s x = some d := by
    rw [restrict_iff,restrict_iff]
    exact ⟨fun h => ⟨le _ _ h.1,h.2⟩,fun h =>
      ⟨Classical.byContradiction fun ne => no ⟨x,d,h.2,h.1,ne⟩,h.2⟩⟩
  cases a : restrictTo old s x with
  | some d => exact ((h d).mp a).symm
  | none =>
    cases c : restrictTo final s x with
    | none => rfl
    | some d => rw [(h d).mpr c] at a; contradiction

structure Scope (n : ℕ) where
  keys : Cache → Finset Digest
  bound : ∀ c, (keys c).card ≤ n
  stable : ∀ old final, Extends old final → ¬Collision old →
    ¬ Adds old final (keys old) → keys old = keys final


namespace Scope

def probe (s : Scope n) : Probe Cache n where
  read c := restrictTo c (s.keys c)
  watch := s.keys
  bound := s.bound
  stable old final le free no := by
    rw [← s.stable old final le free no]
    exact restricted_stable le no

def fixed (keys : Finset Digest) (h : keys.card ≤ n) : Scope n :=
  ⟨fun _ => keys,fun _ => h,fun _ _ _ _ _ => rfl⟩

def widen (s : Scope m) (le : m ≤ n) : Scope n :=
  ⟨s.keys,fun c => (s.bound c).trans le,s.stable⟩

def join (s : Scope m) (t : Scope n) : Scope (m+n) where
  keys c := s.keys c ∪ t.keys c
  bound c := (card_union_le _ _).trans (Nat.add_le_add (s.bound c) (t.bound c))
  stable old final le free no := by
    refine congrArg₂ (· ∪ ·) (s.stable _ _ le free ?_) (t.stable _ _ le free ?_)
    · rintro ⟨x,d,mem,h,k⟩
      exact no ⟨x,d,mem_union.mpr (.inl mem),h,k⟩
    · rintro ⟨x,d,mem,h,k⟩
      exact no ⟨x,d,mem_union.mpr (.inr mem),h,k⟩

def follow (d : Digest) (k : Input → Scope n) : Scope (n+1) where
  keys c := insert d ((Decoder.preimage d c).elim ∅ (fun x => (k x).keys c))
  bound c := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    cases Decoder.preimage d c with
    | none => simp
    | some x => exact (k x).bound c
  stable old final le free no := by
    have eq : Decoder.preimage d old = Decoder.preimage d final := by
      refine Decoder.unaffected le ?_
      rintro ⟨x,u,mem,h,e⟩
      exact no ⟨x,u,mem_insert.mpr (.inl (mem_singleton.mp mem)),h,e⟩
    rw [← eq]
    cases found : Decoder.preimage d old with
    | none => rfl
    | some x =>
      refine congrArg (insert d) ((k x).stable old final le free ?_)
      rintro ⟨y,u,hu,h,e⟩
      exact no ⟨y,u,mem_insert.mpr (.inr (by rw [found]; exact hu)),h,e⟩

theorem inside (d : Digest) (k : Input → Scope n) (c : Cache) :
    d ∈ (follow d k).keys c := mem_insert_self _ _

theorem next (d : Digest) (k : Input → Scope n) {x : Input} (free : ¬Collision old)
    (h : old x = some d) : (k x).keys old ⊆ (follow d k).keys old := by
  intro y hy
  exact mem_insert.mpr (.inr (by rw [Decoder.resolve d free h]; exact hy))

end Scope
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
