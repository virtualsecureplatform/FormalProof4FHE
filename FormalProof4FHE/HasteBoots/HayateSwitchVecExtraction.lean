module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecVerifier

@[expose] public section
/-! Selected-output extraction for an arbitrary measured submission
of proof bytes or raw vectors. The public input is the independently
generated setup file. Its reader validates every limb before verification. -/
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


def execute (w : World) (setup : Bytes) (req : Request) :=
  (Parameters.load setup).elim Outcome.reject fun a =>
    req.run (backend (Single.Xof.hash w)) (Single.Xof.feed w) (Parameters.tail a) a

theorem execute_iff (w : World) (setup : Bytes) (req : Request) (s : Cursor) :
    execute w setup req = .done s ↔ ∃ a, setup = Parameters.file a ∧
      ∃ out, req.packet a = some out ∧ Single.Xof.accepts w out s := by
  simp only [execute,← Parameters.load_iff,Single.Xof.accepts,← run_iff]
  cases Parameters.load setup <;> simp

theorem accepts (w : World) (a : Setup) (req : Request) (s : Cursor) :
    execute w (Parameters.file a) req = .done s ↔
      ∃ out, req.packet a = some out ∧ Single.Xof.accepts w out s := by
  rw [execute,(Parameters.load_iff _ a).mpr rfl]
  exact run_iff _ _ _ _ _ _

abbrev Submit (L : ℕ) (R : Type) := Setup → Output L R → Option Request

variable (prover : Setup → Prover L k R) (send : Submit L R)
    (test : Setup → Output L R → Prop)

def accepted : Event L R :=
  fun a w z =>
    (∃ req s, send a z = some req ∧ execute w (Parameters.file a) req = .done s) ∧ test a z

def liftRequest (a : Setup) (z : Output L R) : Option (Decoded a) :=
  (send a z).bind (Request.packet a)

omit [Fintype R] [DecidableEq R] in
theorem selected : accepted send test = Single.Xof.selected (liftRequest send) test := by
  funext a w z
  apply propext
  simp only [accepted,Single.Xof.selected,accepts,liftRequest,Option.bind_eq_some_iff]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨req,s,h,pf,hp,ok⟩
    exact ⟨pf,s,⟨req,h,hp⟩,ok⟩
  rintro ⟨pf,s,⟨req,h,hp⟩,ok⟩
  exact ⟨req,s,h,pf,hp,ok⟩

theorem extraction (le : j ≤ 2^64) :
    0 ≤ fresh prover (accepted send test) j - Single.Xof.recover prover (liftRequest send) test j ∧
    fresh prover (accepted send test) j - Single.Xof.recover prover (liftRequest send) test j ≤
      1 / (2:ℝ)^129 := by
  rw [selected]
  exact Single.Xof.fresh_extraction prover _ test le

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
