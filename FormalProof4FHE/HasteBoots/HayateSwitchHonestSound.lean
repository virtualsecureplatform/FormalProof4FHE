module
public import FormalProof4FHE.HasteBoots.HayateSwitchHonestReceipt

@[expose] public section
/-! For true ideal-oracle execution with a checked receipt, bound
the probability of any incorrect target or initial sample answer for an
honestly built commitment. Quantify over every proof and continuation
compatible with the same receipt, without a guessing or role factor. -/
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
open HayateGoldSix NativeFields Plan

namespace Honest

variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (enc : X ↪ Bytes) (rest : SetupTail) (output : Visible X B → Receipt)

def wrong (a : Setup) (f : Coins) (h : HayatePurification.Hash X) (v : Visible X B) :=
  ∃ (c : Case a) (more : Coins),
    executed enc rest (output v) (backend (ideal enc h)) ⟨f,more⟩ c ∧
    ¬c.correct (backend (ideal enc h)) ⟨f,more⟩ rest

theorem good_bound (p : Joint X B) (hq : q ≤ 2 * (2^64+2^40)) (ok : Good liveRoots a) :
    chance p q (wrong enc rest output a) ≤ charge q := by
  refine le_trans ?_ (supported enc rest p q (archive enc output) hq
    (joint_protected (guarantee ok)))
  refine HayateLogTransfer.mono p q ?_
  rintro f h v ⟨c,more,pass,bad⟩
  refine ⟨?_,archive_ok pass⟩
  rintro ⟨d,log,_,_,all⟩
  exact bad (observed_ok pass ok log all)

variable (p : Setup → Joint X B) (tails : Setup → SetupTail)
    (output : Setup → Visible X B → Receipt)

def risk (q : ℕ) :=
  mean fun a => chance (p a) q (wrong enc (tails a) (output a) a)

theorem sound (hq : q ≤ 2 * (2^64+2^40)) :
    risk enc p tails output q ≤ 6 / (2:ℝ)^268 + charge q :=
  average (checked_setup liveRoots liveHalf)
    (by unfold charge searchCost HayateQueryCosts.mult overhead; positivity)
    _ (fun a => unit (p a) _) (fun a ok => good_bound enc (tails a) (output a) (p a) hq ok)

theorem sound_pq (hq : q ≤ 2^64+2^40) :
    risk enc p tails output q ≤ 1 / (2:ℝ)^131 :=
  (sound enc p tails output (q := q) (by omega)).trans (ordinary hq)

theorem sound_double (hq : q ≤ 2 * (2^64+2^40)) :
    risk enc p tails output q ≤ 1 / (2:ℝ)^129 :=
  (sound enc p tails output hq).trans (double hq)


end Honest

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
