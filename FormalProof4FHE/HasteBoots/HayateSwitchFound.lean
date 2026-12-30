module
public import FormalProof4FHE.HasteBoots.HayateSwitchPacketRun

@[expose] public section
/-! The terminal event for an arbitrary decoded proof. Success of extraction
requires exactly one nearby base message matching the first replies, its
recovery by the finite extractor, and all requested target equalities. -/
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


namespace Packet

variable {a : Setup} {i : Fin 6} {r : Route (plan (E := K) liveRoots a i)}
    (pf : Packet r) (src : Source Response r) (fmt : r.Format Goldilocks)
    (api : Backend) (f : Feed) (role : Bool)

def firstWord (b : Registry) : BaseWord i :=
  base b (plan (E := K) liveRoots a i) (pf.style.roots 0)

def found (b : Registry) :=
  ∃ z, points src api f (pf.start api.hash b.rest role) = some z ∧
    ∃ msg, chosen liveRoots a i (pf.firstWord b) z pf.answers = {msg} ∧
      extract liveRoots a i (pf.firstWord b) z pf.answers = some msg ∧
      HayateSwitch.targets pf.weights (embed K msg) = pf.targets

theorem choice (h : Report b api.hash names (pf.verify src fmt api f b.rest role))
    (missing : ¬pf.found src api f role b) :
    b.has (setupInput role (b.rest role)) ∧
      Follows b f.first names pf.style (b.seed role) 0 (choiceCode b role src) := by
  have path := pf.opening src fmt api f
    (fail := extractionFailure liveRoots a i (pf.firstWord b) pf.weights pf.targets)
    (s := pf.start api.hash b.rest role) h fun z hz ex => missing ⟨z,hz,ex⟩
  obtain ⟨seeded,ok,seg⟩ := pf.begin_ok path.1
  refine ⟨seeded,?_⟩
  unfold choiceCode
  exact Follows.send (pf.firstWord b,pf.weights,pf.targets) ⟨rfl,ok⟩ seg path.2

end Packet

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
