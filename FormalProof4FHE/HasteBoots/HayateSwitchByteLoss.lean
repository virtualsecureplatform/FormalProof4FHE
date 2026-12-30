module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteTransfer

@[expose] public section
/-! On good setups compare uninstrumented acceptance to actual
measured recovery. The difference is exactly the mass of selected outputs
without a valid log and extraction in the measured database. -/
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

variable (rest : SetupTail) (extra : Extra) (submit : Output L R → Option (Decoded a))

attribute [local instance] registerEq

variable (p : Adversary L R) (q : ℕ) (check : Output L R → Prop)

theorem active (size : Size.Proper rest) :
    let u := instrument rest extra submit p q
    acceptedAt rest extra submit p q check ≤ probability u.circuit (q+23611)
      (fun t z => actual rest extra submit check t (u.output z)) := by
  refine HayateAverage.mono fun t => ?_
  rw [identical rest extra submit p q t (actual rest extra submit check t)]
  exact HayateWave.mono (fun z h => correct rest extra submit check size h) _

theorem loss (size : Size.Proper rest) (ok : Good liveRoots a) (hq : q+23611 ≤ 2^64+2^40) :
    acceptedAt rest extra submit p q check - extractAt q rest extra submit p check ≤
      charge (2*(q+23611)) :=
  sub_le_iff_le_add'.mpr ((active rest extra submit p q check size).trans
    (transfer rest extra submit check (instrument rest extra submit p q) ok hq))

theorem nonneg : 0 ≤ extractAt q rest extra submit p check := by
  rw [← HayateAverage.const (Y := Other L → Suffix) (0:ℝ)]
  exact HayateAverage.mono fun _ => obs_nonneg _ _

def missedAt :=
  observe (instrument rest extra submit p q) (q+23611)
    (fun f v d => shown check v ∧ ¬recovered rest extra submit check f v d)

theorem split_mass {U : Type} [Fintype U] (v : Wave U) (P Q : U → Prop)
    (sub : ∀ i, Q i → P i) :
    mass (cut P v) = mass (cut Q v) + mass (cut (fun i => P i ∧ ¬Q i) v) := by
  simp only [HayateWave.weight,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases ok : Q i
    · simp [ok,sub i ok]
    simp [ok]

theorem identity :
    acceptedAt rest extra submit p q check =
      extractAt q rest extra submit p check + missedAt rest extra submit p q check := by
  rw [← acceptance rest extra submit p q check,← marginal,extractAt,missedAt]
  unfold observe
  rw [← HayateAverage.add]
  refine congrArg mean (funext fun y => ?_)
  unfold HayateLogTransfer.observed HayateFinding.probability
  rw [← HayateAverage.add]
  refine congrArg mean (funext fun f => ?_)
  exact split_mass _ _ _ (fun _ h => displayed rest extra submit check h)


end Extraction

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
