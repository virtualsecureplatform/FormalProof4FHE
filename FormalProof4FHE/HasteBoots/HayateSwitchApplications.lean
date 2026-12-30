module
public import FormalProof4FHE.HasteBoots.HayateSwitchExtraction

@[expose] public section
/-! The checked-output theorem for decoded proofs. The verifier result
must be done, and all logged answers must be genuine. No events are
conditioned on acceptance or a good setup. The theorem allows adaptive
choice of the role, statement and proof. -/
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
    (enc : X ↪ Bytes) (p : Setup → Joint X B) (tails : Setup → SetupTail)
    (out : Setup → Ledger X (Visible X B))


def supportRisk (q : ℕ) :=
  mean fun a => chance (p a) q (failure enc (tails a) (p a) q a (out a)).actual

theorem support_bound (hq : q ≤ 2 * (2^64+2^40)) :
    supportRisk enc p tails out q ≤ 6 / (2:ℝ)^268 + charge q :=
  average live_protected (by unfold charge searchCost HayateQueryCosts.mult overhead; positivity)
    _ (fun _ => unit _ _) (fun a hp => supported enc (tails a) (p a) q (out a) hq hp)

theorem support_pq (hq : q ≤ 2^64+2^40) :
    supportRisk enc p tails out q ≤ 1 / (2:ℝ)^131 :=
  (support_bound enc p tails out (q := q) (by omega)).trans (ordinary hq)

theorem support_double (hq : q ≤ 2 * (2^64+2^40)) :
    supportRisk enc p tails out q ≤ 1 / (2:ℝ)^129 :=
  (support_bound enc p tails out hq).trans (double hq)

/-- Chosen proof and hash answers, plus the packed continuation after
any exhausted challenge prefix. -/
structure Submission (a : Setup) where
  api : Backend
  more : Coins
  proof : Decoded a

variable (submit : ∀ a : Setup, Coins → Visible X B → Submission a)

def verified (a : Setup) (f : Coins) (v : Visible X B) :=
  let u := submit a f v
  accepted enc (tails a) ((out a).names v) ((out a).log f v) u.api ⟨f,u.more⟩ u.proof

def extracted (a : Setup) (f : Coins) (z : Space X B) :=
  let u := submit a f z.1
  verified enc tails out submit a f z.1 ∧ seen ((out a).log f z.1) z.2 ∧
    ∃ free : z.2.CollisionFree, u.proof.found u.api ⟨f,u.more⟩ (frozen enc (tails a) z.2 free)

def acceptProbability (q : ℕ) :=
  mean fun a => chance (p a) q (fun f h v =>
    verified enc tails out submit a f v ∧ agrees ((out a).log f v) h)

def extractProbability (q : ℕ) :=
  mean fun a => HayateLogTransfer.observed (p a) q (extracted enc tails out submit a)

theorem extract_mono :
    extractionMass enc p tails out (verified enc tails out submit) q ≤
      extractProbability enc p tails out submit q := by
  refine HayateAverage.mono fun a => HayateAverage.mono fun f => HayateWave.mono ?_ _
  intro z h
  obtain ⟨⟨pass,log⟩,free,all⟩ := h
  let u := submit a f z.1
  exact ⟨pass,log,free,all u.api u.more u.proof pass⟩

theorem decoded_bound (hq : q ≤ 2 * (2^64+2^40)) :
    acceptProbability enc p tails out submit q ≤
      extractProbability enc p tails out submit q + (6 / (2:ℝ)^268 + charge q) :=
  (extraction enc p tails out (verified enc tails out submit) hq).trans
    (add_le_add_left (extract_mono enc p tails out submit) _)

theorem decoded_pq (hq : q ≤ 2^64+2^40) :
    acceptProbability enc p tails out submit q ≤
      extractProbability enc p tails out submit q + 1 / (2:ℝ)^131 :=
  (decoded_bound enc p tails out submit (q := q) (by omega)).trans
    (add_le_add_right (ordinary hq) _)

theorem decoded_double (hq : q ≤ 2 * (2^64+2^40)) :
    acceptProbability enc p tails out submit q ≤
      extractProbability enc p tails out submit q + 1 / (2:ℝ)^129 :=
  (decoded_bound enc p tails out submit hq).trans (add_le_add_right (double hq) _)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
