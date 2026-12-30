module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameFile
public import FormalProof4FHE.HasteBoots.HayateSwitchVecGap
public import FormalProof4FHE.HasteBoots.HayateSwitchVecBinding

@[expose] public section
/-! Binding and extraction with the actual normal frame return as
the event. The verifier takes the generated setup file and arbitrary
submitted vectors or bytes. The event contains no receipt, shape
hypothesis, or agreement witness. -/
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
open HayateSwitch.Source.Linked (runs acceptsRequest request_iff runs_iff)
open InputIndexedOracle (World law)
open Single (Output)
open Single.Xof (Prover Event fresh)
variable {L k j : ℕ} {R : Type} [Fintype R] [DecidableEq R]
variable (prover : Setup → Prover L k R)

def bad (send : Submissions L R) : Event L R :=
  fun a w z =>
    let api := backend (Single.Xof.hash w)
    ∃ msg req t, send a z = some (msg,req) ∧
      rightSize msg req.statement ∧ returns w (Parameters.file a) req t ∧
      anchored api msg req.statement a ∧
      ∃ pf, HayateSwitch.Source.Reader.submission req.proof = some (some pf) ∧
        ¬ correct api (Single.Xof.feed w) (Parameters.tail a) msg req.statement pf a

def selected (send : Submit L R) (test : Setup → Output L R → Prop) : Event L R :=
  fun a w z =>
    (∃ req t, send a z = some req ∧ returns w (Parameters.file a) req t) ∧ test a z

omit [Fintype R] [DecidableEq R] in
theorem bad_eq (send : Submissions L R) : bad send = Rust.bad send := by
  funext a w z
  simp only [bad,Rust.bad,invalid,returns_iff,HayateSwitch.Source.Reader.submission_eq,
    Option.some.injEq]

omit [Fintype R] [DecidableEq R] in
theorem selected_eq (send : Submit L R) (test : Setup → Output L R → Prop) :
    selected send test = Rust.accepted send test := by
  funext a w z
  simp only [selected,accepted,returns_iff]

theorem binding (send : Submissions L R) (le : j ≤ 2^64) :
    fresh prover (bad send) j ≤ 1 / (2:ℝ)^129 := by
  rw [bad_eq]
  exact Rust.binding prover send le

theorem extraction (send : Submit L R) (test : Setup → Output L R → Prop) (le : j ≤ 2^64) :
    0 ≤ fresh prover (selected send test) j - returnMass prover send test j ∧
    fresh prover (selected send test) j - returnMass prover send test j ≤ 1 / (2:ℝ)^129 := by
  rw [selected_eq]
  exact vector_extraction prover send test le

end Release

end Rust

end Replay

end Wire

end
end FormalProof4FHE.HasteBoots.HayateSwitch
