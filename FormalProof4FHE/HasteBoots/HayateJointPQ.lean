module
public import FormalProof4FHE.HasteBoots.HayateJointJudge

@[expose] public section
/-! Full registered PBS integrity and public extraction in the interleaved two-function experiment. The same visible output can admit multiple proofs, claims or valid interpretations. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign (Setup Good checked_setup)
open HayateCircuit (Claim)
open PublicCoin (Response)
open NativeRootMessage (Digest)
open Circuit (Statement integrity)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit.Replay
variable {a : Setup} {k : ℕ}
open Experiment (Table pcs outer)
open HayateSide (Memory Visible Space)
open HayateConsistency (seen agrees)
open HayateExceptions (loss)
open HayateRequests (Reader)
open HayateDatabase (cache)
open Wire (Bytes)
open Wire.Replay (Feed)
open Wire.Replay (Names Coins SetupTail frozen Covers)
open Verifier (Packet)

variable {D χ B : Type} [DecidableEq D] {dense : ℕ}

open Experiment (Record Clean Process supported)
open HayateLogTransfer (chance observed)
open HayateAverage (mean)
open HayateExtractor (recover evaluate)


variable [DecidableEq χ] {m : Rotation k} {s : Key k}

variable [Fintype D] [Fintype χ] [Fintype B] [DecidableEq B] {q : ℕ}

namespace Judge
section
variable {W : Type}
variable (v : Judge D χ W a m s) (enc : χ ↪ Bytes) (rest : SetupTail)

def actual (dense : ℕ) (f : Experiment.Table D) (h : HayatePurification.Hash χ)
    (z : W) := v.breach enc rest f z dense ∧ agrees (v.log f z) h

def no_extraction (dense : ℕ) (f : Experiment.Table D) (h : HayatePurification.Hash χ)
    (z : W) := v.missed enc rest f z dense ∧ agrees (v.log f z) h

omit [Fintype D] [Fintype χ] [Fintype B] [DecidableEq B] in
theorem exact : v.no_extraction enc rest dense = v.actual enc rest dense := by
  funext f h z
  exact propext (and_congr_left' (v.same enc rest f z))

end

variable (v : Judge D χ (Visible χ B) a m s) (enc : χ ↪ Bytes) (rest : SetupTail)

variable (adv : Process D χ B) (q : ℕ)

theorem failure_le :
    chance adv q (v.actual enc rest dense) ≤ chance adv q
      (Experiment.failure enc (Seed.parse dense) rest v.record adv q a).actual := by
  refine HayateLogTransfer.mono adv q fun f h z bad => ⟨?_,bad.2⟩
  rintro ⟨_,_,_,clean⟩
  exact v.secured enc rest f z clean bad.1

theorem fixed (hq : q ≤ 2*(2^64+2^40)) (ok : Good liveRoots a) :
    chance adv q (v.actual enc rest dense) ≤ Experiment.total q :=
  (v.failure_le enc rest adv q).trans (Experiment.transfer enc (Seed.parse dense) rest
    v.record adv q hq ok)

variable (tail : Setup → SetupTail) (out : ∀ a : Setup, Judge D χ (Visible χ B) a m s)
    (p : Setup → Process D χ B)

def risk (dense : ℕ) := mean fun a => chance (p a) q ((out a).actual enc (tail a) dense)

def fail_to_extract (dense : ℕ) :=
  mean fun a => chance (p a) q ((out a).no_extraction enc (tail a) dense)

theorem sound (hq : q ≤ 2*(2^64+2^40)) :
    risk enc q tail out p dense ≤ 6 / (2:ℝ)^268 + Experiment.total q :=
  Wire.Replay.average (checked_setup liveRoots liveHalf) (Experiment.nonneg q)
    _ (fun a => Experiment.unit (p a) _) (fun a ok => (out a).fixed enc (tail a) (p a) q hq ok)

theorem pq (hq : q ≤ 2^64+2^40) :
    risk enc q tail out p dense ≤ 1 / (2:ℝ)^130 :=
  (sound enc q tail out p (by omega)).trans (Experiment.ordinary hq)

theorem pq128 (hq : q ≤ 2*(2^64+2^40)) :
    risk enc q tail out p dense ≤ 1 / (2:ℝ)^128 ∧
    fail_to_extract enc q tail out p dense ≤ 1 / (2:ℝ)^128 := by
  have h := (sound enc q tail out p (dense := dense) hq).trans (Experiment.doubled hq)
  exact ⟨h,by simpa only [fail_to_extract,risk,exact] using h⟩

end Judge
end Circuit.Replay

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
