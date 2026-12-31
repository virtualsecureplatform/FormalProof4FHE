module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadChain

@[expose] public section
/-! Prove the hash address invariant by induction over the scalar suffix, including the final message and every compressed column. -/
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

open Size (fields_ok request_ok answers_ok batch_ok)
open Plan

theorem test (cond : Prop) : stays L s (if cond then .done s else .reject) := by
  intro t log ht
  split at ht
  · cases ht; exact log
  contradiction

theorem columns {fmt : Format p} {op : Sparse} {γ : Fin p.d → K} {ids : p.Draws}
    {k : (p.Col → K) → Cursor → Outcome} (le : fmt.width ≤ 96)
    (tail : ∀ y t, stays L t (k y t)) :
    stays L s (inspectColumns api fmt root op γ ids s k) := by
  intro t log ht
  unfold inspectColumns at ht
  split at ht
  · contradiction
  · rename_i keys auth
    refine tail _ (s.record keys) _ (writable.merge.mpr ⟨log,?_⟩) ht
    unfold Format.authenticate Backend.authenticate at auth
    split at auth
    · exact leaves (le.trans (by decide)) auth
    contradiction

theorem digest (x : Digest) : Size.Short [⟨8,List.ofFn x⟩] := by
  intro f mem
  obtain rfl := List.mem_singleton.mp mem
  simp only [List.length_ofFn]
  decide +kernel

theorem suffix {coin : Sampler Response K} {style : Metadata} (route : Route p)
    (enc : route.Format Goldilocks) (c : Channels Response route)
    (pf : Body route) (fmt : Format p) (i : ℕ) (v : View p)
    (hp : Size.Layout route) (le : fmt.width ≤ 96) :
    stays L s (verifyBody api f style coin route enc c pf fmt i v s) := by
  induction route generalizing i s with
  | last p =>
    rw [verifyBody]
    refine update (H := api.hash) (fields_ok (v := List.ofFn pf.1) 12 ?_) ?_
    · rw [List.length_ofFn]; exact (Size.head hp).1
    exact draw (request_ok 4 p.count) fun _ _ => columns le fun _ _ => test _
  | @step p q l tail ih =>
    have child := Size.head (r := tail) hp.2
    rw [verifyBody]
    refine update (H := api.hash) (digest (style.roots (i+1))) ?_
    refine draw (request_ok 3 (q.m*q.t)) fun _ _ => ?_
    refine update (H := api.hash) (answers_ok child pf.1) ?_
    refine draw (request_ok 4 p.count) fun ids _ => ?_
    refine columns le fun y _ => ?_
    refine draw (batch_ok hp.1 (v.sparse y) ids) fun _ _ => ?_
    refine scalar_steps _ _ _ fun _ _ _ => ih _ _ _ _ _ _ hp.2 ?_
    exact Nat.mul_le_mul_right 6 child.2.1

end ByteOracle.Xof.Deferred.Packed.Adaptive.Range

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
