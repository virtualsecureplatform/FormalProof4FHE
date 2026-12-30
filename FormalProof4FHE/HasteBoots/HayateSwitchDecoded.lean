module
public import FormalProof4FHE.HasteBoots.HayateSwitchFound

@[expose] public section
/-! Specialize the static verifier to the two live schedules and permit a
choice of role as part of the outcome. A reported failure of extraction
implies the event charged by terminal-database replay. -/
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


abbrev Decoded (a : Setup) :=
  Packet (switching (E := K) liveRoots a) ⊕ Packet (rotation (E := K) liveRoots a)

variable {a : Setup} {api : Backend}

theorem Packet.list_claim {i : Fin 6} {r : Route (plan (E := K) liveRoots a i)}
    {pf : Packet r} {src : Source Response r} {role : Bool}
    (ok : pf.found src api f role b) :
    BaseClaim liveRoots a i (pf.firstWord b) pf.weights pf.targets := by
  obtain ⟨z,_,ex⟩ := ok
  exact Classical.byContradiction fun h =>
    false_fails (a := a) (i := i) (g := liveRoots)
      (pf.firstWord b,pf.weights,pf.targets) h z pf.answers ex

namespace Decoded

def verify (api : Backend) (f : Feed) (rest : SetupTail) : Decoded a → Outcome
  | .inl pf => pf.verify (switchSource liveRoots a) (keyFormat liveRoots a) api f rest false
  | .inr pf => pf.verify (rotateSource liveRoots a) (mainFormat liveRoots a) api f rest true

def found (api : Backend) (f : Feed) (b : Registry) : Decoded a → Prop
  | .inl pf => pf.found (switchSource liveRoots a) api f false b
  | .inr pf => pf.found (rotateSource liveRoots a) api f true b

def claim (b : Registry) : Decoded a → Prop
  | .inl pf => BaseClaim liveRoots a 0 (pf.firstWord b) pf.weights pf.targets
  | .inr pf => BaseClaim liveRoots a 2 (pf.firstWord b) pf.weights pf.targets

theorem valid {pf : Decoded a} (h : pf.found api f b) : pf.claim b := by
  unfold Decoded at pf
  cases pf with
  | inl t =>
    exact Packet.list_claim (pf := t) (src := switchSource liveRoots a)
      (api := api) (f := f) (role := false) h
  | inr t =>
    exact Packet.list_claim (pf := t) (src := rotateSource liveRoots a)
      (api := api) (f := f) (role := true) h

theorem sound {pf : Decoded a} (h : Report b api.hash names (pf.verify api f b.rest))
    (missing : ¬pf.found api f b) : charged a b f.first names := by
  unfold Decoded at pf
  cases pf with
  | inl t =>
    obtain ⟨seed,run⟩ := t.choice (switchSource liveRoots a) (keyFormat liveRoots a)
      api f false (b := b) h missing
    exact Follows.charge (style := t.style) (role := false) seed run
  | inr t =>
    obtain ⟨seed,run⟩ := t.choice (rotateSource liveRoots a) (mainFormat liveRoots a)
      api f true (b := b) h missing
    exact Follows.charge (style := t.style) (role := true) seed run

end Decoded

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
