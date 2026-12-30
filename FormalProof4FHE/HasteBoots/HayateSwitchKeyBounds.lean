module
public import FormalProof4FHE.HasteBoots.HayateSwitchKeyFrames

@[expose] public section
/-! The only variable-length external input is the setup. Once
it fits, an accepted proof of either role accesses only bounded byte keys. -/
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

namespace Size
variable {api : Backend} {xs ys : List Bytes} {root : Digest} {rest : SetupTail}


namespace BoundedRun

theorem body {coin : Sampler Response K} (route : Route p)
    (enc : route.Format Goldilocks) (c : Channels Response route)
    (pf : Body route) (fmt : Format p) (i : ℕ) (v : View p)
    (hp : Layout route) (le : fmt.width ≤ 96) :
    BoundedRun s (verifyBody api f style coin route enc c pf fmt i v s) := by
  induction route generalizing i s with
  | last p =>
    rw [verifyBody]
    refine feed (H := api.hash) (fields_ok (v := List.ofFn pf.1) 12 ?_) ?_
    · rw [List.length_ofFn]; exact (head hp).1
    exact draw (request_ok 4 p.count) fun _ _ => columns le fun _ _ => test _
  | @step p q l tail ih =>
    have child := head (r := tail) hp.2
    have sch : Short [⟨8,List.ofFn (style.roots (i+1))⟩] := by
      intro x mem
      obtain rfl := List.mem_singleton.mp mem
      simp only [List.length_ofFn]; decide +kernel
    rw [verifyBody]
    refine feed (H := api.hash) sch ?_
    refine draw (request_ok 3 (q.m*q.t)) fun _ _ => ?_
    refine feed (H := api.hash) (answers_ok child pf.1) ?_
    refine draw (request_ok 4 p.count) fun ids _ => ?_
    refine columns le fun y _ => ?_
    refine draw (batch_ok hp.1 (v.sparse y) ids) fun _ _ => ?_
    refine scalar_steps _ _ _ fun _ _ _ => ih _ _ _ _ _ _ hp.2 ?_
    exact Nat.mul_le_mul_right 6 child.2.1

theorem run {r : Route p} (pf : Packet r) (src : Source Response r)
    (enc : r.Format Goldilocks) (hp : Layout r) :
    BoundedRun s (pf.run src enc api f s) := by
  unfold Packet.run
  refine draw (request_ok 3 (p.m*p.t)) fun _ _ => ?_
  refine feed (H := api.hash) (answers_ok (head hp) pf.answers) ?_
  exact grouped _ _ fun _ _ => body _ _ _ _ _ _ _ hp ((head hp).2.1.trans (by decide))

end BoundedRun

theorem packet {r : Route p} {pf : Packet r} {src : Source Response r}
    {enc : r.Format Goldilocks} {role : Bool} (ok : Proper rest) (hp : Layout r)
    (done : pf.verify src enc api f rest role = .done s) : Fits s.queries :=
  BoundedRun.run (s := pf.start api.hash rest role) (api := api) (f := f)
    pf src enc hp s (Fits.start _ _ _ ok (head hp)) done

theorem bounded {a : Setup} {pf : Decoded a} (ok : Proper rest)
    (done : pf.verify api f rest = .done s) : Fits s.queries := by
  unfold Decoded at pf
  cases pf with
  | inl pf =>
    exact packet (pf := pf) (src := switchSource liveRoots a) (enc := keyFormat liveRoots a)
      (api := api) (f := f) (role := false) ok (valid a).1 done
  | inr pf =>
    exact packet (pf := pf) (src := rotateSource liveRoots a) (enc := mainFormat liveRoots a)
      (api := api) (f := f) (role := true) ok (valid a).2 done

end Size


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
