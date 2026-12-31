module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadMerkle

@[expose] public section
/-! Framing preserves the hash domain across state updates and field challenges, with the stored seed address carried through unchanged. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open InputIndexedOracle (Byte)
open HayateGoldSix (K)
open NativeTranscript (utf8)
open Verifier (P)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
namespace ByteOracle.Xof.Deferred.Packed.Adaptive.Range
variable {L n d : ℕ} {i : Fin 6} {a : Setup} {p q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor} {api : Backend} {f : Feed} {rest : SetupTail}
    {H : Wire.Hash} {keys : List Bytes} {root : Digest}

open Size (fields_ok request_ok)
variable {out : Outcome} {X : Type} {coin : Sampler Response K}

theorem setup (h : Size.Proper rest) (role : Bool) : fixed (setupInput role (rest role)) := by
  refine ⟨h _,?_,?_⟩
  · exact (by decide : (some (104 : Byte)) ≠ some 0)
  exact (by decide : (some (115 : Byte)) ≠ some 100)

theorem link (d : Digest) (i : Byte) (x : Bytes) (short : x.length ≤ 2^26) :
    fixed (chain d i x) := by
  refine ⟨Size.Fits.chain_le _ _ short,?_,?_⟩
  · exact (by decide : (some (104 : Byte)) ≠ some 0)
  exact (by decide : (some (99 : Byte)) ≠ some 100)

theorem feed_ok {fs : List Frame} (h : writable L s.queries) (ok : Size.Short fs) :
    writable L (Cursor.feed H s fs).queries := by
  induction fs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    rw [Cursor.feed]
    refine ih (writable.merge.mpr ⟨h,list ?_⟩) (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact link _ _ _ (ok x List.mem_cons_self)

def stays (L : ℕ) (s : Cursor) (out : Outcome) :=
  ∀ t, writable L s.queries → out = .done t → writable L t.queries

theorem update {fs : List Frame} (ok : Size.Short fs) (h : stays L (Cursor.feed H s fs) out) :
    stays L s out :=
  fun _ log ht => h _ (feed_ok log ok) ht

theorem draw {fs : List Frame} {get : Response → Option X} {k : X → Cursor → Outcome}
    (ok : Size.Short fs) (tail : ∀ x t, stays L t (k x t)) :
    stays L s (sample H f s fs get k) := by
  intro t log ht
  unfold sample at ht
  dsimp only at ht
  split at ht
  · contradiction
  · exact tail _ (Cursor.feed H s fs).ask _ (feed_ok (H := H) log ok) ht

theorem scalar_steps (d : ℕ) (v : K) (polys : Fin d → Poly2 K)
    {k : (Fin d → K) → K → Cursor → Outcome}
    (tail : ∀ γ value t, stays L t (k γ value t)) :
    stays L s (scalars H f coin d s v polys k) := by
  induction d generalizing v s with
  | zero => exact tail _ _ _
  | succ d ih =>
    rw [scalars]
    refine update (H := H) (fields_ok (v := [(polys 0).1,(polys 0).2]) 10 ?_) ?_
    · simp only [List.length_cons,List.length_nil]; decide +kernel
    exact draw (request_ok 11 1) fun z t => ih _ _ fun γ => tail (Fin.cons z γ)

end ByteOracle.Xof.Deferred.Packed.Adaptive.Range

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
