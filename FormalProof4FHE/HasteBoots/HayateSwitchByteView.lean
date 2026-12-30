module
public import FormalProof4FHE.HasteBoots.HayateSwitchBytePQ

@[expose] public section
/-! Measuring the compressed database preserves every event
on the prover and verifier registers after the oracle is averaged. This
gives an exact marginal law, including probabilities of rare outputs. -/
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
open HayateClean (Work)
open HayateWide (Reads)
open HayateWire (contents)

namespace Single

open HayateWide.Reversible (Circuit probability Realized)
variable {L : ℕ} {R : Type} [Fintype R] [DecidableEq R]

namespace Extraction
open HayateWave (Wave cut mass)

variable [Fintype X] [DecidableEq X]

theorem restrict [Fintype V] (v : HayatePurification.Hash X → Wave V) (check : V → Prop) :
    mass (cut (fun z => check z.1) (HayatePurification.wrap v)) =
      mean fun h => mass (cut check (v h)) := by
  rw [← HayatePurification.mass_eq (fun h => cut check (v h))]
  congr 1
  funext z
  by_cases ok : check z.1 <;> simp [cut,HayatePurification.wrap,ok,Matrix.mulVec,dotProduct]

theorem visible [Fintype B] [DecidableEq B] (p : Joint X B) (q : ℕ)
    (e : Coins → Visible X B → Prop) :
    HayateLogTransfer.observed p q (fun f z => e f z.1) =
      chance p q (fun f _ v => e f v) := by
  refine congrArg mean (funext fun f => ?_)
  rw [p.simulated]
  exact restrict _ _


end Extraction

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
