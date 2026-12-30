module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashCount

@[expose] public section
/-! Composable accounting for a completed run. The count of challenge
addresses is exact. The count of digests is an upper bound because
authentication can share paths. -/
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
open HayateDesign

namespace Replay

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}


def Usage (s : Cursor) (out : Outcome) (hashes draws : ℕ) :=
  ∀ t, out = .done t →
    t.queries.length ≤ s.queries.length + hashes ∧ t.draws.length = s.draws.length + draws

theorem Cursor.calls (H : Hash) (s : Cursor) (xs : List Frame) :
    (Cursor.feed H s xs).queries.length = s.queries.length + xs.length := by
  induction xs generalizing s with
  | nil => simp [Cursor.feed]
  | cons x xs ih =>
    rw [Cursor.feed,ih]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

namespace Usage
variable {api : Backend} {root : Digest} {out : Outcome} {X : Type}
    {coin : Sampler Response K}

theorem test (result : Prop) : Usage s (if result then .done s else .reject) 0 0 := by
  intro t ht
  split at ht
  · cases ht; simp
  contradiction

theorem feed (xs : List Frame) (tail : Usage (Cursor.feed H s xs) out m n) :
    Usage s out (xs.length+m) n := by
  intro t ht
  simpa only [Cursor.calls,Cursor.count,Nat.add_assoc] using tail t ht

theorem sample_step {xs : List Frame} {read : Response → Option X} {k : X → Cursor → Outcome}
    (tail : ∀ x t, Usage t (k x t) m n) :
    Usage s (sample H f s xs read k) (xs.length+m) (1+n) := by
  intro t ht
  unfold sample at ht
  dsimp only at ht
  split at ht
  · contradiction
  · simpa only [Cursor.ask,List.length_append,List.length_singleton,Cursor.calls,Cursor.count,
      Nat.add_assoc] using tail _ _ _ ht

theorem columns {fmt : Format p} {op : Sparse}
    {γ : Fin p.d → K} {ids : p.Draws} {k : (p.Col → K) → Cursor → Outcome}
    (tail : ∀ y t, Usage t (k y t) m n) :
    Usage s (inspectColumns api fmt root op γ ids s k) (treeCost p+m) n := by
  intro t ht
  unfold inspectColumns at ht
  split at ht
  · contradiction
  · rename_i keys ok
    have bound := opening_cost ok
    obtain ⟨calls,draws⟩ := tail _ _ _ ht
    simp only [Cursor.record,List.length_append] at calls draws
    exact ⟨by omega,draws⟩

theorem scalar_steps (d : ℕ) (v : K) (polys : Fin d → Poly2 K)
    {k : (Fin d → K) → K → Cursor → Outcome}
    (tail : ∀ γ value t, Usage t (k γ value t) m n) :
    Usage s (scalars H f coin d s v polys k) (2*d+m) (d+n) := by
  induction d generalizing v s with
  | zero => rw [scalars,mul_zero,zero_add,zero_add]; exact tail _ _ _
  | succ d ih =>
    rw [scalars,show 2*(d+1)+m = 1+(1+(2*d+m)) by omega,show d+1+n = 1+(d+n) by omega]
    apply feed (xs := [fieldFrame 10 [(polys 0).1,(polys 0).2]]) (m := 1+(2*d+m))
    exact sample_step (m := 2*d+m) (n := d+n) fun z t => ih _ _ fun γ => tail (Fin.cons z γ)

end Usage

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
