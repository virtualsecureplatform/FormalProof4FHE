module
public import FormalProof4FHE.HasteBoots.HayateSwitchEmits
public import FormalProof4FHE.HasteBoots.HayateSwitchDecoded

@[expose] public section
/-! Check the label sequence on each accepting path. The digest requests
and raw XOF reads are disjoint by their byte prefixes, for all choices
of proof buffers, metadata and public weight binding. -/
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
variable {api : Backend} {names' : List Byte} {xs ys : List Bytes} {r t : List Byte}


namespace Emits

def bodyTags : {p : Plan K} → Route p → List Byte
  | _,.last _ => [12,4]
  | _,@Route.step _ _ _ q _ tail => [8,3,6,4,9,5] ++ scalarTags q.d ++ bodyTags tail

theorem body {coin : Sampler Response K} (route : Route p)
    (enc : route.Format Goldilocks) (c : Channels Response route)
    (pf : Body route) (fmt : Format p) (i : ℕ) (v : View p) :
    Emits s (verifyBody api f style coin route enc c pf fmt i v s) (bodyTags route) := by
  induction route generalizing i s with
  | last p =>
    rw [verifyBody,bodyTags]
    refine feed (H := api.hash) (r := [4]) [fieldFrame 12 (List.ofFn pf.1)] ?_
    exact draw (fs := [request 4 p.count]) (r := []) fun _ _ =>
      columns fun _ _ => test _
  | @step p q l tail ih =>
    rw [verifyBody,bodyTags,List.append_assoc]
    let tags := scalarTags q.d ++ bodyTags tail
    refine feed (H := api.hash) (r := [3,6,4,9,5] ++ tags)
      [⟨8,List.ofFn (style.roots (i+1))⟩] ?_
    refine draw (fs := [request 3 (q.m*q.t)]) (r := [6,4,9,5] ++ tags) fun _ _ => ?_
    refine feed (H := api.hash) (r := [4,9,5] ++ tags) [fieldFrame 6 (flatten pf.1)] ?_
    refine draw (fs := [request 4 p.count]) (r := [9,5] ++ tags) fun ids _ => ?_
    refine columns fun y _ => ?_
    exact draw (fs := batchFrames (v.sparse y) ids) (r := tags) fun _ _ =>
      scalar_steps _ _ _ fun _ _ _ => ih _ _ _ _ _ _

theorem run {route : Route p} (pf : Packet route) (src : Source Response route)
    (enc : route.Format Goldilocks) :
    Emits s (pf.run src enc api f s) ([3,6,7] ++ bodyTags route) := by
  unfold Packet.run
  refine draw (fs := [request 3 (p.m*p.t)]) (r := [6,7] ++ bodyTags route) fun _ _ => ?_
  refine feed (H := api.hash) (r := 7 :: bodyTags route) [fieldFrame 6 (flatten pf.answers)] ?_
  exact grouped _ _ fun _ _ => body _ _ _ _ _ _ _

end Emits

def labelsFor (r : Route p) (mode : Mode) :=
  [0,weightTag mode,2,3,6,7] ++ Emits.bodyTags r

theorem verify_tags {route : Route p} {pf : Packet route} {src : Source Response route}
    {enc : route.Format Goldilocks} {rest : SetupTail} {role : Bool}
    (done : pf.verify src enc api f rest role = .done s) :
    Trace s.queries (labelsFor route pf.style.mode) :=
  Emits.run (api := api) (f := f) pf src enc _ s (Trace.opening pf api.hash rest role) done

variable {a : Setup} {rest : SetupTail}

theorem key_tags {pf : Packet (switching (E := K) liveRoots a)}
    (done : Decoded.verify (a := a) api f rest (.inl pf) = .done s) :
    Trace s.queries (labelsFor (switching (E := K) liveRoots a) pf.style.mode) :=
  verify_tags (pf := pf) (src := switchSource liveRoots a) (enc := keyFormat liveRoots a)
    (api := api) (f := f) (rest := rest) (role := false) done

theorem main_tags {pf : Packet (rotation (E := K) liveRoots a)}
    (done : Decoded.verify (a := a) api f rest (.inr pf) = .done s) :
    Trace s.queries (labelsFor (rotation (E := K) liveRoots a) pf.style.mode) :=
  verify_tags (pf := pf) (src := rotateSource liveRoots a) (enc := mainFormat liveRoots a)
    (api := api) (f := f) (rest := rest) (role := true) done

theorem separate {pf : Decoded a} (done : pf.verify api f rest = .done s) :
    ∀ k ∈ s.queries, ∀ d, k ≠ Registry.shakeInput d := by
  unfold Decoded at pf
  cases pf with
  | inl pf => exact (key_tags done).no_draw
  | inr pf => exact (main_tags done).no_draw

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
