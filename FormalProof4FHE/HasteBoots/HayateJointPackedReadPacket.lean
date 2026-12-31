module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadSuffix

@[expose] public section
/-! The joint first layer may span 1,024 physical rows. Its input sizes follow from the layout and the public stage parameters. -/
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

variable (pf : Verifier.Packet i tail) (src : Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks)

theorem header_short (seed : Digest) :
    Size.Short (Joint.header (i := i) seed pf.point pf.targets) := by
  have points : (List.ofFn pf.point).length ≤ 262144 := by
    rw [List.length_ofFn]
    exact (Nat.log2_le_self _).trans ((show ∀ j, (stage j).K ≤ 262144 by decide +kernel) i)
  have values : (List.ofFn pf.targets).length ≤ 262144 := by
    rw [List.length_ofFn]
    exact pf.width.isLt.trans (by decide)
  intro t ht
  simp only [Joint.header,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · decide +kernel
  · simp only [List.length_ofFn];decide +kernel
  · exact fields_ok 1 points _ List.mem_cons_self
  exact fields_ok 2 values _ List.mem_cons_self

theorem inspect {mix : Scales (pf.width.val+1) Ext} {ids : (P a i).Draws}
    {next : (Col i → Ext) → Cursor → Outcome}
    (more : ∀ y t, stays L t (next y t)) :
    stays L s (pf.inspect api mix ids s next) := by
  intro t log ok
  unfold Verifier.Packet.inspect at ok
  split at ok
  · contradiction
  rename_i keys opened
  exact more _ (s.record keys) _
    (writable.merge.mpr ⟨log,group_keys (i := i) pf.width.isLt opened⟩) ok

theorem transition (z : Samples i Ext) (mix : Scales (pf.width.val+1) Ext)
    (hp : Size.Layout (.step l tail)) :
    stays L s (pf.transition src enc api f z mix s) := by
  have child := Size.head (r := tail) hp.2
  rw [Verifier.Packet.transition]
  refine update (H := api.hash) (digest ((pf.style api.hash).roots 1)) ?_
  refine draw (request_ok 3 (q.m*q.t)) fun _ _ => ?_
  refine update (H := api.hash) (answers_ok child pf.replies) ?_
  refine draw (request_ok 4 (P a i).count) fun ids _ => ?_
  refine inspect pf fun y _ => ?_
  refine draw (batch_ok hp.1 _ ids) fun _ _ => ?_
  refine scalar_steps _ _ _ fun _ _ _ => suffix _ _ _ _ _ _ _ hp.2 ?_
  exact Nat.mul_le_mul_right 6 child.2.1

theorem packet {role : Bool} (hp : Size.Layout (.step l tail)) (good : Size.Proper rest)
    (key : ∃ j, ByteOracle.enc L j = pf.key)
    (pass : pf.verify src enc api f rest role = .done s) : writable L s.queries := by
  have le : (flat pf.answers).length ≤ 262144 := by
    rw [flat,List.length_ofFn]
    exact (Nat.mul_le_mul hp.1.2.2.1 pf.width.isLt).trans (by decide)
  have begin : writable L (pf.baseCursor api.hash rest role).queries := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact encodable (setup good role) _
    rw [List.mem_singleton.mp mem]
    exact key
  have run : stays L (pf.start api.hash rest role)
      (pf.run src enc api f (pf.start api.hash rest role)) := by
    rw [Verifier.Packet.run]
    refine draw (request_ok 3 ((P a i).m*(P a i).t)) fun _ _ => ?_
    refine update (H := api.hash) (fields_ok 6 le) ?_
    exact draw (request_ok 7 _) fun _ _ => transition pf src enc _ _ hp
  exact run _ (feed_ok (H := api.hash) begin (header_short pf _)) pass

end ByteOracle.Xof.Deferred.Packed.Adaptive.Range

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
