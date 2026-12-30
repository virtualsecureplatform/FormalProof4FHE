module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameReplay
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateLaw

@[expose] public section
/-! Binding and extraction for fresh setup files emitted by the extracted
generator. Its ideal source is independent of the verifier oracle. File
creation, random reads, writes and flush are modeled as successful. -/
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

namespace Release
open HayateSwitch.Source
open MeasureTheory
open HayateWave (mass cut)
open HayateWide.Reversible (run)
open InputIndexedOracle (World law)
open Single (Output)
open Single.Xof (Prover Event fresh)
variable {L k j : ℕ} {R : Type} [Fintype R] [DecidableEq R]
variable (prover : Setup → Prover L k R)


def generated (event : Event L R) (q : ℕ) :=
  Creation.average fun a =>
    ∫ w, mass (cut (event a w) (run (prover a) (Single.Xof.oracle L k w) q)) ∂law

def extracted (send : Submit L R) (test : Setup → Output L R → Prop) (q : ℕ) :=
  Creation.average fun a => ∫ w, returnsAt prover send test a w q ∂law

theorem generated_eq (event : Event L R) (q : ℕ) :
    generated prover event q = fresh prover event q := by
  rw [generated,Creation.average_eq]
  rfl

theorem extracted_eq (send : Submit L R) (test : Setup → Output L R → Prop) (q : ℕ) :
    extracted prover send test q = returnMass prover send test q := by
  rw [extracted,Creation.average_eq]
  rfl

theorem generated_binding (send : Submissions L R) (le : j ≤ 2^64) :
    generated prover (bad send) j ≤ 1 / (2:ℝ)^129 := by
  rw [generated_eq]
  exact binding prover send le

theorem generated_extraction (send : Submit L R) (test : Setup → Output L R → Prop)
    (le : j ≤ 2^64) :
    0 ≤ generated prover (selected send test) j - extracted prover send test j ∧
    generated prover (selected send test) j - extracted prover send test j ≤ 1 / (2:ℝ)^129 := by
  rw [generated_eq,extracted_eq]
  exact extraction prover send test le

end Release

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
