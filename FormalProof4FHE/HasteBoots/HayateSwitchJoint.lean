module
public import FormalProof4FHE.HasteBoots.HayateSwitchCost

@[expose] public section
/-! Two independent ideal functions for transcript challenges and 512-bit
digests, with interleaved quantum access to both. The proof first bounds
failure on the measured database and then transfers a checked log to the
true hash table. No hash record is fixed before the computation. -/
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
variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (enc : X ↪ Bytes) (rest : SetupTail) (p : Joint X B)

def tracked (a : Setup) (names : Visible X B → Names) (f : Coins) (z : Space X B) :=
  failed enc rest a f (names z.1) z.2

theorem searched (names : Visible X B → Names) (hq : q ≤ 2 * (2^64+2^40)) :
    observed p q (fun f z => ∃ i, Rule.hit enc (mark rest a names i) f z) ≤ searchCost q := by
  refine (HayateExceptions.any p q (fun i => Rule.hit enc (mark rest a names i))).trans ?_
  have h (i : Fin 25) : observed p q (Rule.hit enc (mark rest a names i)) ≤
      HayateQueryCosts.mult q * (1 / (2:ℝ)^266) + 1 / (2:ℝ)^178 :=
    (Rule.find enc p _ hq (by positivity) (cheap a rest (fun v => names v i))).trans
      (HayateQueryCosts.one hq (by positivity))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,searchCost] using
    (sum_le_sum (s := univ) fun i _ => h i)

theorem measured (names : Visible X B → Names) (hq : q ≤ 2 * (2^64+2^40))
    (hp : Dialogue.Protected 25 (Program a)) :
    observed p q (tracked enc rest a names) ≤ searchCost q + 1 / (2:ℝ)^310 := by
  let hit := fun f z => ∃ i, Rule.hit enc (mark rest a names i) f z
  let clash := fun _ : Coins => HayateMeasurement.collision (X := X) (B := B)
  refine le_trans (b := observed p q (fun f z => hit f z ∨ clash f z)) ?_
    ((HayateExceptions.union p q hit clash).trans (add_le_add (searched enc rest p names hq)
      (HayateMeasurement.collisions enc p hq)))
  refine HayateAverage.mono fun f => HayateWave.mono ?_ _
  intro z hz
  by_cases free : z.2.CollisionFree
  · exact Or.inl (mark_hit enc rest hp hz free)
  · exact Or.inr free


theorem actual (out : Ledger X (Visible X B)) (hq : q ≤ 2 * (2^64+2^40))
    (hp : Dialogue.Protected 25 (Program a)) :
    chance p q (ledger enc rest a out).actual ≤ charge q := by
  refine (HayateLogTransfer.transfer p q _).trans (add_le_add_left ?_ _)
  refine le_trans ?_ (measured enc rest p out.names hq hp)
  refine HayateAverage.mono fun f => HayateWave.mono ?_ _
  exact fun z pass => pass.1 z.2 pass.2

theorem random_setup (p : Setup → Joint X B) (tails : Setup → SetupTail)
    (out : Setup → Ledger X (Visible X B)) (hq : q ≤ 2 * (2^64+2^40)) :
    mean (fun a => chance (p a) q (ledger enc (tails a) a (out a)).actual) ≤
      6 / (2:ℝ)^268 + charge q :=
  average live_protected (by unfold charge searchCost HayateQueryCosts.mult overhead; positivity)
    _ (fun a => unit (p a) _) (fun a h => actual enc (tails a) (p a) (out a) hq h)

theorem pq (p : Setup → Joint X B) (tails : Setup → SetupTail)
    (out : Setup → Ledger X (Visible X B)) (hq : q ≤ 2^64+2^40) :
    mean (fun a => chance (p a) q (ledger enc (tails a) a (out a)).actual) ≤
      1 / (2:ℝ)^131 :=
  (random_setup enc p tails out (q := q) (by omega)).trans (ordinary hq)

theorem pq_double (p : Setup → Joint X B) (tails : Setup → SetupTail)
    (out : Setup → Ledger X (Visible X B)) (hq : q ≤ 2 * (2^64+2^40)) :
    mean (fun a => chance (p a) q (ledger enc (tails a) a (out a)).actual) ≤
      1 / (2:ℝ)^129 :=
  (random_setup enc p tails out hq).trans (double hq)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
