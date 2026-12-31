module
public import FormalProof4FHE.HasteBoots.HayateJointShared

@[expose] public section
/-! Transfer simultaneous extraction to the actual challenge
and hash functions, retaining output support, consistency and size.
The adversary, verifier and statement may depend on the public setup. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire PublicCoin
open HayateDesign (Setup Good checked_setup)
open NativeRootMessage (Digest)
open Wire.Replay (Coins Names SetupTail Ledger searchCost)
open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateDatabase (Probe cache)
open HayateProbeFinding (Rule)
open HayateExceptions (Tests loss)
open HayateAverage (mean)
open HayateHalting (Fits)
open HayateQueryCosts (mult)
open Quantum OracleSpec
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Experiment

variable {D V X B : Type} [DecidableEq D] {bs ks : List Bool} {a : Setup} {q : ℕ}

variable [DecidableEq X]

variable [Fintype D] [Fintype X] [Fintype B] [DecidableEq B]
    (enc : X ↪ Bytes) (parse : Parse) (rest : SetupTail)
    (r : Record D X (Visible X B) bs ks) (p : Process D X B) (q : ℕ)

def supported (a : Setup) (f : Table D) (v : Visible X B) :=
  ∃ d : Memory X, d.size ≤ q ∧ (p.joint q).run f q (v,d) ≠ 0 ∧ Clean enc parse rest r a f v d

def failure (a : Setup) : Transcript (Address D) Response X (Visible X B) where
  log := r.log
  cap := r.cap
  check f v := ¬supported enc parse rest r p q a f v

theorem on_support {f : Table D} {z : Space X B} (ok : Good liveRoots a)
    (h : (failure enc parse rest r p q a).simulated f z) (nz : (p.joint q).run f q z ≠ 0) :
    marked enc parse rest r a f z := by
  by_contra safe
  have thin : z.2.size ≤ q := Nat.le_of_not_gt fun gt =>
    nz ((p.simulation f q q le_rfl).2 z gt)
  exact h.1 ⟨z.2,thin,nz,no_mark enc parse rest r ok h.2 safe⟩

theorem transfer (hq : q ≤ 2 * (2^64+2^40)) (ok : Good liveRoots a) :
    chance p q (failure enc parse rest r p q a).actual ≤ total q := by
  refine (HayateLogTransfer.transfer p q _).trans ?_
  refine le_trans (add_le_add_left ?_ _) (measured (a := a) enc parse rest r p hq)
  exact HayateAverage.mono fun _ => Wire.Replay.support_le fun _ h nz =>
    on_support enc parse rest r p q ok h nz

def missed (a : Setup) (f : Table D) (z : Space X B) :=
  seen (r.log f z.1) z.2 ∧ ¬Clean enc parse rest r a f z.1 z.2

theorem measured_cache (hq : q ≤ 2 * (2^64+2^40)) (ok : Good liveRoots a) :
    observed p q (missed enc parse rest r a) + overhead ≤ total q := by
  refine le_trans (add_le_add_left ?_ _) (measured (a := a) enc parse rest r p hq)
  refine HayateAverage.mono fun f => HayateWave.mono ?_ _
  intro z h
  exact Classical.byContradiction fun safe => h.2 (no_mark enc parse rest r ok h.1 safe)

variable (parsers : Setup → Parse) (tails : Setup → SetupTail)
    (out : Setup → Record D X (Visible X B) bs ks) (adv : Setup → Process D X B)

def risk := mean fun a => chance (adv a) q
  (failure enc (parsers a) (tails a) (out a) (adv a) q a).actual

theorem extraction (hq : q ≤ 2 * (2^64+2^40)) :
    risk enc q parsers tails out adv ≤ 6 / (2:ℝ)^268 + total q :=
  Wire.Replay.average (checked_setup liveRoots liveHalf) (nonneg q)
    _ (fun a => unit (adv a) _) (fun a ok => transfer enc (parsers a) (tails a) (out a)
      (adv a) q hq ok)

theorem pq (hq : q ≤ 2^64+2^40) :
    risk enc q parsers tails out adv ≤ 1 / (2:ℝ)^130 :=
  (extraction enc q parsers tails out adv (by omega)).trans (ordinary hq)

theorem pq_double (hq : q ≤ 2*(2^64+2^40)) :
    risk enc q parsers tails out adv ≤ 1 / (2:ℝ)^128 :=
  (extraction enc q parsers tails out adv hq).trans (doubled hq)

end Experiment

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
