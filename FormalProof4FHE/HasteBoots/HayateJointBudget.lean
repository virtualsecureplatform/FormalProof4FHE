module
public import FormalProof4FHE.HasteBoots.HayateJointDomains

@[expose] public section
/-! Charge the two projected openings, all outer transcript
challenges, one database collision and one terminal log comparison.
Both roles share the setup, so its exceptional probability enters once. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire PublicCoin
open HayateDesign (Setup)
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

def total (q : ℕ) := searchCost q + searchCost q + HayateQueryCosts.combined q

theorem increasing : Monotone total := by
  intro i j le
  unfold total searchCost mult
  exact add_le_add (by gcongr) (HayateQueryCosts.increasing le)

theorem nonneg (q : ℕ) : 0 ≤ total q := by
  unfold total searchCost HayateQueryCosts.combined HayateQueryCosts.role mult
    HayateQueryCosts.cap HayateQueryCosts.stop overhead
  positivity

theorem ordinary (hq : q ≤ 2^64+2^40) :
    6 / (2:ℝ)^268 + total q ≤ 1 / (2:ℝ)^130 := by
  refine (add_le_add_right (increasing hq) _).trans ?_
  norm_num [total,searchCost,mult,HayateQueryCosts.combined,HayateQueryCosts.role,
    HayateQueryCosts.cap,HayateQueryCosts.stop,overhead]

theorem doubled (hq : q ≤ 2*(2^64+2^40)) :
    6 / (2:ℝ)^268 + total q ≤ 1 / (2:ℝ)^128 := by
  refine (add_le_add_right (increasing hq) _).trans ?_
  norm_num [total,searchCost,mult,HayateQueryCosts.combined,HayateQueryCosts.role,
    HayateQueryCosts.cap,HayateQueryCosts.stop,overhead]

variable [Fintype D] [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

abbrev Process (D X B : Type) [DecidableEq D] [Fintype D] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] := HayateTwoOracles.Program (Address D) Response X B

variable (enc : X ↪ Bytes) (parse : Parse) (rest : SetupTail) (p : Process D X B)

def alarms (a : Setup) (names : Visible X B → Names) (f : Table D) (z : Space X B) :=
  ∃ i, Rule.hit enc (first (ReplayJoint.mark parse rest a names i)) f z

theorem searched (names : Visible X B → Names) (hq : q ≤ 2 * (2^64+2^40)) :
    observed p q (alarms enc parse rest a names) ≤ searchCost q := by
  let r := fun i => first (D := D) (ReplayJoint.mark parse rest a names i)
  refine (HayateExceptions.any p q (fun i => Rule.hit enc (r i))).trans ?_
  have h (i : Fin 25) : observed p q (Rule.hit enc (r i)) ≤
      mult q * (1 / (2:ℝ)^266) + 1 / (2:ℝ)^178 :=
    (Rule.find enc p _ hq (by positivity) (first_cheap (by positivity)
      (ReplayJoint.cheap parse a rest (fun v => names v i)))).trans
      (HayateQueryCosts.one hq (by positivity))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,searchCost] using
    (sum_le_sum (s := univ) fun i _ => h i)

omit [Fintype D] [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] in
theorem uncharged {names : Visible X B → Names} {f : Table D} {z : Space X B}
    (hp : Dialogue.Protected 25 (ReplayJoint.Program a))
    (free : z.2.CollisionFree) (ok : ¬alarms enc parse rest a names f z) :
    ¬ReplayJoint.failed enc parse rest a (pcs f) (names z.1) z.2 := by
  intro bad
  obtain ⟨i,hit⟩ := ReplayJoint.mark_hit enc parse rest hp bad free
  exact ok ⟨i,(first_hit _ _ _ _ free).mpr hit⟩

theorem unit (event : Table D → HayatePurification.Hash X → Visible X B → Prop) :
    chance p q event ≤ 1 := by
  apply HayateAverage.le
  intro f
  have h := p.unit_mass f q
  rw [HayatePurification.mass_eq] at h
  exact (HayateAverage.mono (fun h => HayateWave.lighter (event f h) _)).trans h

end Experiment

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
