module
public import FormalProof4FHE.HasteBoots.HayateSwitchSupport

@[expose] public section
/-! A success-probability extraction guarantee. Run the same computation
with compressed hash queries, measure its terminal database and apply
the finite message extractor. This gives a lower bound on successful
measured extraction in terms of real acceptance, even when a predicate
on the visible output selects the runs of interest. -/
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
variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] (enc : X ↪ Bytes)
    (rest : SetupTail) (p : Joint X B) (out : Ledger X (Visible X B))


def selected (test : Coins → Visible X B → Prop) : Transcript Digest Response X (Visible X B) where
  log := out.log
  cap := out.cap
  check := test

def recoveredAt (a : Setup) (test : Coins → Visible X B → Prop) (f : Coins) (z : Space X B) :=
  (selected out test).simulated f z ∧
    extractsAll enc rest a f (out.names z.1) (out.log f z.1) z.2

theorem split_output (test : Coins → Visible X B → Prop) :
    HayateLogTransfer.observed p q (selected out test).simulated ≤
      HayateLogTransfer.observed p q (recoveredAt enc rest out a test) +
      HayateLogTransfer.observed p q (missed enc rest a out) := by
  refine le_trans ?_ (HayateExceptions.union p q (recoveredAt enc rest out a test)
    (missed enc rest a out))
  refine HayateAverage.mono fun f => HayateWave.mono ?_ _
  intro z hz
  by_cases ok : extractsAll enc rest a f (out.names z.1) (out.log f z.1) z.2
  · exact .inl ⟨hz,ok⟩
  · exact .inr ⟨hz.2,ok⟩

theorem extract_cost (test : Coins → Visible X B → Prop) (hq : q ≤ 2 * (2^64+2^40))
    (hp : Dialogue.Protected 25 (Program a)) :
    chance p q (selected out test).actual -
      HayateLogTransfer.observed p q (recoveredAt enc rest out a test) ≤ charge q := by
  have h := (HayateLogTransfer.transfer p q (selected out test)).trans
    (add_le_add_left ((split_output (a := a) enc rest p out test).trans
      (add_le_add_right (measured_output enc rest p q out hq hp) _)) _)
  unfold charge
  linarith

theorem obs_nonneg (event : Coins → Space X B → Prop) :
    0 ≤ HayateLogTransfer.observed p q event := by
  rw [← HayateAverage.const (Y := Coins) (0:ℝ)]
  exact HayateAverage.mono fun _ => HayateWave.nonneg _

variable (p : Setup → Joint X B) (tails : Setup → SetupTail)
    (out : Setup → Ledger X (Visible X B)) (test : Setup → Coins → Visible X B → Prop)

def realMass (q : ℕ) :=
  mean fun a => chance (p a) q (selected (out a) (test a)).actual

def extractionMass (q : ℕ) :=
  mean fun a => HayateLogTransfer.observed (p a) q (recoveredAt enc (tails a) (out a) a (test a))

theorem extraction (hq : q ≤ 2 * (2^64+2^40)) :
    realMass p out test q ≤ extractionMass enc p tails out test q + (6 / (2:ℝ)^268 + charge q) := by
  let r := fun a => chance (p a) q (selected (out a) (test a)).actual
  let t := fun a => HayateLogTransfer.observed (p a) q
    (recoveredAt enc (tails a) (out a) a (test a))
  have h : mean (fun a => r a - t a) ≤ 6 / (2:ℝ)^268 + charge q :=
    average live_protected (by unfold charge searchCost HayateQueryCosts.mult overhead; positivity)
      _ (fun a => (sub_le_self _ (obs_nonneg (p a) _)).trans (unit _ _))
      (fun a hp => extract_cost enc (tails a) (p a) (out a) (test a) hq hp)
  have eq : mean (fun a => r a - t a) = mean r - mean t := by
    unfold mean
    rw [sum_sub_distrib,sub_div]
  rw [eq] at h
  exact (sub_le_iff_le_add'.mp h)

theorem extraction_pq (hq : q ≤ 2^64+2^40) :
    realMass p out test q ≤ extractionMass enc p tails out test q + 1 / (2:ℝ)^131 :=
  (extraction enc p tails out test (q := q) (by omega)).trans (add_le_add_right (ordinary hq) _)

theorem extraction_double (hq : q ≤ 2 * (2^64+2^40)) :
    realMass p out test q ≤ extractionMass enc p tails out test q + 1 / (2:ℝ)^129 :=
  (extraction enc p tails out test hq).trans (add_le_add_right (double hq) _)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
