module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateSecurity
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitExecuted

@[expose] public section
/-! The original-table check is the normal root return of the
extracted constructor. The file verifier and that constructor
use the same ideal byte oracle through the extracted eight-way
hash paths. The bad event takes arbitrary submitted proof bytes
or vectors and raw, possibly noncanonical, table entries. -/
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

def verified (w : World) (file : Bytes) (req : Request) (t : Cursor) :=
  Linked.acceptsFile (Sponge.engine (Single.Xof.hash w)) (Single.Xof.feed w) t file req

theorem verified_iff (w : World) (file : Bytes) (req : Request) (t : Cursor) :
    verified w file req t ↔ returns w file req t := by
  rw [verified,Sponge.engine_eq]
  rfl

def committed_bad (send : Submissions L R) : Event L R :=
  fun a w z =>
    let H := Single.Xof.hash w
    ∃ msg req t, send a z = some (msg,req) ∧
      Commit.Rows.submittedRoot H a req.statement msg = some req.statement.root ∧
      verified w (Parameters.file a) req t ∧
      ∃ pf, Reader.submission req.proof = some (some pf) ∧
        ¬ correct (Sponge.engine H) (Single.Xof.feed w) (Parameters.tail a) msg req.statement pf a

def verified_selected (send : Submit L R) (test : Setup → Output L R → Prop) : Event L R :=
  fun a w z =>
    (∃ req t, send a z = some req ∧ verified w (Parameters.file a) req t) ∧ test a z

omit [Fintype R] [DecidableEq R] in
theorem committed_bad_eq (send : Submissions L R) : committed_bad send = bad send := by
  funext a w z
  simp only [committed_bad,bad,Commit.Rows.submitted_iff,verified_iff,Sponge.engine_eq,
    and_assoc,and_left_comm]

omit [Fintype R] [DecidableEq R] in
theorem verified_selected_eq (send : Submit L R) (test : Setup → Output L R → Prop) :
    verified_selected send test = selected send test := by
  funext a w z
  simp only [verified_selected,selected,verified_iff]

theorem committed_binding (send : Submissions L R) (le : j ≤ 2^64) :
    fresh prover (committed_bad send) j ≤ 1 / (2:ℝ)^129 := by
  rw [committed_bad_eq]
  exact binding prover send le

theorem generated_committed_binding (send : Submissions L R) (le : j ≤ 2^64) :
    generated prover (committed_bad send) j ≤ 1 / (2:ℝ)^129 := by
  rw [committed_bad_eq]
  exact generated_binding prover send le

theorem generated_verified_extraction (send : Submit L R) (test : Setup → Output L R → Prop)
    (le : j ≤ 2^64) :
    0 ≤ generated prover (verified_selected send test) j - extracted prover send test j ∧
    generated prover (verified_selected send test) j - extracted prover send test j ≤ 1 / (2:ℝ)^129 := by
  rw [verified_selected_eq]
  exact generated_extraction prover send test le

end Release
end Rust
end Replay
end Wire

end
end FormalProof4FHE.HasteBoots.HayateSwitch
