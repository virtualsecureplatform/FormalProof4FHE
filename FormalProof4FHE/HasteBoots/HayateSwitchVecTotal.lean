module
public import FormalProof4FHE.HasteBoots.HayateSwitchDecided

@[expose] public section
/-! A single exceptional null set suffices for every setup file and
submission, even when chosen adaptively after seeing the oracle. -/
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
open MeasureTheory
open Supply (decided)
variable {w : World} {b : Bytes} {req : Request}


theorem total_packet (ok : Sampling.complete w) (api : Backend) (rest : SetupTail)
    (out : Decoded a) :
    decided (out.verify api (Single.Xof.feed w) rest) := by
  unfold Decoded at out
  cases out with
  | inl pf => exact Supply.packet pf _ _ _ _ (Supply.key ok a)
  | inr pf => exact Supply.packet pf _ _ _ _ (Supply.main ok a)

theorem total (ok : Sampling.complete w) (b : Bytes) (req : Request) :
    decided (execute w b req) := by
  rw [execute]
  cases Parameters.load b with
  | none => exact Or.inl rfl
  | some a =>
    simp only [Option.elim_some,run_eq]
    cases req.packet a with
    | none => exact Or.inl rfl
    | some out => exact total_packet ok _ _ out

theorem decides :
    ∀ᵐ w ∂law, ∀ b req, execute w b req = .reject ∨ ∃ s, execute w b req = .done s := by
  filter_upwards [Sampling.all_complete] with w ok
  exact total ok

theorem no_exhaustion : ∀ᵐ w ∂law, ∀ b req s, execute w b req ≠ .dry s := by
  filter_upwards [decides] with w ok
  intro b req s
  rcases ok b req with reject | ⟨t,done⟩
  · rw [reject]; simp
  rw [done]; simp

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
