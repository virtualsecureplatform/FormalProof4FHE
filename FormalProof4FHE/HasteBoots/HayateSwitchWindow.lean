module
public import FormalProof4FHE.HasteBoots.HayateSwitchWatch

@[expose] public section
/-! Follow the recorded predecessor of each SHAKE256 state. The inspection
is bounded even on malformed records. On a recorded chain it includes
all earlier states and every digest needed by its metadata. -/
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

set_option maxRecDepth 4000
set_option maxHeartbeats 320000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
def link (p : Digest × Frame) := chain p.1 p.2.tag p.2.data

theorem link_inj : Function.Injective link := by
  rintro ⟨s,⟨a,x⟩⟩ ⟨t,⟨b,y⟩⟩ h
  obtain ⟨rfl,rfl,rfl⟩ := chain_inj h
  rfl

local instance : Nonempty Frame := ⟨⟨0,[]⟩⟩

def predecessor (xs : Bytes) := Function.invFun link xs

theorem predecessor_link (d : Digest) (x : Frame) :
    predecessor (chain d x.tag x.data) = (d,x) :=
  Function.leftInverse_invFun link_inj (d,x)

def budget : ℕ → ℕ
  | 0 => 1
  | n+1 => budget n + 2^26 + 1

def window : (n : ℕ) → Digest → Scope (budget n)
  | 0,d => Scope.fixed {d} (by simp [budget])
  | n+1,d => Scope.follow d fun x =>
      (window n (predecessor x).1).join (extra (predecessor x).2)

def inspect (d : Digest) : Probe Cache (2^40) :=
  (window 256 d).probe.weaken (by decide +kernel)

theorem window_top (n : ℕ) (d : Digest) (c : Cache) : d ∈ (window n d).keys c := by
  cases n with
  | zero => exact mem_singleton_self _
  | succ n => exact Scope.inside _ _ _

theorem window_previous (n : ℕ) (d : Digest) (x : Frame) (free : ¬ Collision old)
    (z : Digest) (h : old (chain d x.tag x.data) = some z) :
    (window n d).keys old ∪ (extra x).keys old ⊆ (window (n+1) z).keys old := by
  rw [window]
  refine subset_trans ?_ (Scope.next _ _ free h)
  rw [predecessor_link]
  exact Subset.rfl


namespace Registry

variable {b : Registry} {role : Bool} {s : Finset Digest} {xs : List Frame}

def kept (b : Registry) (s : Finset Digest) (role : Bool) (xs : List Frame) :=
  (∀ l, l <+: xs → b.run role l ∈ s) ∧ ∀ x ∈ xs, (extra x).keys b.cache ⊆ s

theorem kept_prefix {l : List Frame} (h : b.kept s role xs) (pre : l <+: xs) :
    b.kept s role l := ⟨fun _ ht => h.1 _ (ht.trans pre),fun _ hx => h.2 _ (pre.mem hx)⟩

theorem capture (h : b.Recorded role xs) {n : ℕ} (cap : xs.length ≤ n) :
    b.kept ((window n (b.run role xs)).keys b.cache) role xs := by
  induction h generalizing n with
  | start =>
    refine ⟨?_,by simp⟩
    intro l hl
    have : l = [] := by simpa using hl
    exact this ▸ window_top _ _ _
  | @next xs old x last ih =>
    cases n with
    | zero => simp at cap
    | succ n =>
      have prev := ih (n := n) (by simpa using cap)
      have inc := window_previous n (b.run role xs) x b.unique _ last
      rw [run_next]
      constructor
      · intro l hl
        by_cases eq : l = xs ++ [x]
        · rw [eq,run_next]; exact window_top _ _ _
        have pre : l <+: xs := by
          have lt := lt_of_le_of_ne hl.length_le (fun e => eq (hl.eq_of_length e))
          have len : l.length ≤ xs.length := by simpa [Nat.lt_succ_iff] using lt
          exact List.prefix_iff_eq_take.mpr ((List.prefix_iff_eq_take.mp hl).trans
            (List.take_append_of_le_length len))
        exact inc (mem_union.mpr (.inl (prev.1 _ pre)))
      · intro y hy u hu
        rcases List.mem_append.mp hy with mem|mem
        · exact inc (mem_union.mpr (.inl (prev.2 y mem hu)))
        · obtain rfl := List.mem_singleton.mp mem
          exact inc (mem_union.mpr (.inr hu))

end Registry
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
