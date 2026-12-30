module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecDelivery

@[expose] public section
/-! Mass of selected successful returns of the canonical vector
extractor. The oracle circuit and extractor are fixed before selection. -/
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

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}
open InputIndexedOracle (World law)
open Single (Output)
open Single.Xof (Prover Event fresh)
variable {L k j : ℕ} {R : Type} [Fintype R] [DecidableEq R]
open MeasureTheory
variable (prover : Setup → Prover L k R) (send : Submit L R)
    (test : Setup → Output L R → Prop)


def returnsAt (a : Setup) (w : World) (j : ℕ) :=
  Single.Extraction.observe (Single.Extraction.instrument (Parameters.tail a)
    (Single.Xof.extra w) (liftRequest send a)
    (Single.Xof.short (prover a) (Single.Xof.suffix L k w)) j) (j+23611)
    (fun f v d => selectedReturn a (Single.Xof.extra w) send f v d test)

theorem returnsAt_eq (a : Setup) (w : World) (j : ℕ) :
    returnsAt prover send test a w j =
      Single.Extraction.extractAt j (Parameters.tail a) (Single.Xof.extra w) (liftRequest send a)
        (Single.Xof.short (prover a) (Single.Xof.suffix L k w)) (test a) := by
  rw [returnsAt,Single.Extraction.extractAt]
  refine congrArg (Single.Extraction.observe _ _) ?_
  funext f v d
  exact propext (emits _ _ _ _ _ _ _)

def returnMass (j : ℕ) :=
  ∫ y, ∫ w, returnsAt prover send test (Parameters.generate y) w j ∂law ∂law

theorem returnMass_eq (j : ℕ) :
    returnMass prover send test j = Single.Xof.recover prover (liftRequest send) test j := by
  simp only [returnMass,returnsAt_eq,Single.Xof.recover]

theorem vector_extraction (le : j ≤ 2^64) :
    0 ≤ fresh prover (accepted send test) j - returnMass prover send test j ∧
    fresh prover (accepted send test) j - returnMass prover send test j ≤ 1 / (2:ℝ)^129 := by
  rw [returnMass_eq]
  exact extraction prover send test le

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
