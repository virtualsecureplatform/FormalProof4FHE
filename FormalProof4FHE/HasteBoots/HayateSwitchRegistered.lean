module
public import FormalProof4FHE.HasteBoots.HayateSwitchTranscript

@[expose] public section
/-! A bound on the actual probability of registered extraction failures using
the recursive hash-chain labels. The record is fixed before the challenge
table. It covers the reached hash chains and the announced weight blocks. -/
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

open HayateGoldSix NativeFields

variable {S : Type} {d t : ℕ} {p : Plan K}
open HayateFiatShamir HayateDesign
open scoped ENNReal

/-- The choice of mode, roots, role, words and messages is made by the
quantum output. Validity is checked only along its replayed path. -/
structure Submission (a : Setup) (adv : Attack (Option Digest)) where
  metadata : adv.Leaf → Metadata
  strategy : adv.Leaf → (joint liveRoots a).Play

variable {a : Setup} {adv : Attack (Option Digest)}

def Submission.event (out : Submission a adv) (b : Registry) :=
  (b.transcript (g := liveRoots) (a := a) out.metadata out.strategy).event 25

theorem digest_quantum (b : Setup → Registry) (adv : Setup → Attack (Option Digest))
    (out : ∀ a, Submission a (adv a)) :
    avg (fun a => (adv a).probability ((out a).event (b a))) ≤
      ENNReal.ofReal (1 / (2:ℝ)^131) :=
  registered_quantum adv fun a =>
    (b a).transcript (g := liveRoots) (a := a) (out a).metadata (out a).strategy

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
