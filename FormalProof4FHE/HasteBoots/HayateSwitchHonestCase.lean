module
public import FormalProof4FHE.HasteBoots.HayateSwitchHonestRoot

@[expose] public section
/-! An honest commitment is parameterized by its original message.
Packets, their claimed weights and targets, and the role can all be selected
adaptively. The conclusion covers the first sample replies as well. -/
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

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}
open HayateGoldSix NativeFields Plan

namespace Honest

variable {b : Registry} {H : Hash} {api : Backend} {f : Feed} {rest : SetupTail}
    {i : Fin 6} {r : Route (plan (E := K) liveRoots a i)}

def accurate (msg : BaseTable i) (pf : Packet r) (src : Source Response r)
    (api : Backend) (f : Feed) (rest : SetupTail) (role : Bool) :=
  targets pf.weights (embed K msg) = pf.targets ∧
    ∃ z, Packet.points src api f (pf.start api.hash rest role) = some z ∧
      HayateSwitch.read (idx i) z (embed K msg) = pf.answers

theorem accurate_of_found {msg : BaseTable i} {pf : Packet r} {src : Source Response r}
    {role : Bool} (ok : Good liveRoots a) (log : Stored b H (keys H a i msg))
    (rooted : pf.style.roots 0 = commit H a i msg)
    (ex : pf.found src api f role b) : accurate msg pf src api f b.rest role := by
  obtain ⟨targets,z,draw,_,_,answers⟩ := recovered ok log rooted ex
  exact ⟨targets,z,draw,answers⟩

abbrev Case (a : Setup) :=
  (BaseTable 0 × Packet (switching (E := K) liveRoots a)) ⊕
  (BaseTable 2 × Packet (rotation (E := K) liveRoots a))

namespace Case

def proof : Case a → Decoded a
  | .inl (_,pf) => .inl pf
  | .inr (_,pf) => .inr pf

def calls (H : Hash) : Case a → List Bytes
  | .inl (msg,_) => keys H a 0 msg
  | .inr (msg,_) => keys H a 2 msg

def rooted (H : Hash) : Case a → Prop
  | .inl (msg,pf) => pf.style.roots 0 = commit H a 0 msg
  | .inr (msg,pf) => pf.style.roots 0 = commit H a 2 msg

def correct (api : Backend) (f : Feed) (rest : SetupTail) : Case a → Prop
  | .inl (msg,pf) => accurate msg pf (switchSource liveRoots a) api f rest false
  | .inr (msg,pf) => accurate msg pf (rotateSource liveRoots a) api f rest true

theorem valid {c : Case a} (ok : Good liveRoots a) (log : Stored b H (c.calls H))
    (same : c.rooted H) (ex : c.proof.found api f b) : c.correct api f b.rest := by
  unfold Case at c
  cases c with
  | inl t =>
    obtain ⟨msg,pf⟩ := t
    exact accurate_of_found (H := H) (b := b) (msg := msg) (pf := pf) (src := switchSource liveRoots a) (role := false)
      (api := api) (f := f) ok log same ex
  | inr t =>
    obtain ⟨msg,pf⟩ := t
    exact accurate_of_found (H := H) (b := b) (msg := msg) (pf := pf) (src := rotateSource liveRoots a) (role := true)
      (api := api) (f := f) ok log same ex

theorem bound (H : Hash) (c : Case a) : (c.calls H).length < 2^21 := by
  unfold Case at c
  cases c with
  | inl t =>
    obtain ⟨msg,pf⟩ := t
    have count := key_count H a 0 msg
    have sz : 2 * (stage 0).N = 16384 := by decide +kernel
    rw [sz] at count
    simp only [calls]; omega
  | inr t =>
    obtain ⟨msg,pf⟩ := t
    have count := key_count H a 2 msg
    have sz : 2 * (stage 2).N = 2^21 := by decide +kernel
    rw [sz] at count
    simp only [calls]; omega

theorem quiet (H : Hash) (c : Case a) : Trace (c.calls H) [] := by
  unfold Case at c
  cases c <;> exact silent _ _ _

end Case


end Honest

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
