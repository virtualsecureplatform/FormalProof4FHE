module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontRoot
import all FormalProof4FHE.HasteBoots.WhirHonestWideReserve
import all FormalProof4FHE.HasteBoots.WhirHonestWidePrice
import all FormalProof4FHE.HasteBoots.WhirHonestWideStages

@[expose] public section
/-! Keep the exact probe and opening costs for twenty blocks of 2^42 commands. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEightyPrice
open WhirHonestWindowBridge (budget ledger linear)
open WhirHonestWideOpening (price)
open WhirHonestWideChain (overhead)
open WhirHonestWidePrice (ceiling)
noncomputable section


def window : ℕ := 20 * 2^42

/-- Use the four actual auxiliary coset prices before rounding. -/
private theorem query (g : ℕ) (grind : g = 17 ∨ g = 18) :
    WhirHonestAdaptiveRounds.price window g ≤ (window : ENNReal) * (601 / (1000 * 2^130)) := by
  have bound : WhirCausalQueries.sumPrice g ≤ 601 / (1000 * 2^130) := by
    rcases grind with rfl | rfl <;> decide +kernel
  apply mul_le_mul_of_nonneg_left _ bot_le
  have h := WhirRomSecurity.ofReal_rat_le_of_le bound
  push_cast at h
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat] at h
  exact h

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2000000 in
private theorem numeric :
    budget window (2^46) (2^94) + (overhead window + (window : ENNReal) * (601 / (1000 * 2^130))) +
      (window : ENNReal) * (1 / 2^174) ≤
      27 / 2^86 := by
  refine (add_le_add (add_le_add le_rfl (add_le_add
    (WhirHonestWidePrice.minor window (by decide)) le_rfl)) le_rfl).trans ?_
  unfold budget ledger linear WhirBatchBridge.budget WhirLedgerCandidates.cost
    WhirPriorScalars.rate WhirCacheAgreement.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [window,WhirHonestTightPairs.limit,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]


theorem opening (pow18 : Bool) (b n : ℕ) (hn : b * n ≤ 2^140) :
    price pow18 window b n ≤ 27 / 2^86 :=
  le_trans le_self_add ((add_le_add (add_le_add (WhirHonestWidePrice.linearBound window b n hn)
    (add_le_add le_rfl (query _ (by split <;> decide)))) le_rfl).trans numeric)

open WhirHonestWideStages (cacheRisk)

set_option exponentiation.threshold 512 in
private theorem stages (q : ℕ) (hq : q = window) :
    (((1 / 2^120 + 27 / 2^86) + ((q : ENNReal) * (1 / 2^135) + q * (1 / 2^135))) +
      (WhirAdaptiveJoint.budget q 20 + WhirAdaptiveJoint.budget q 20)) + cacheRisk q ≤
        28 / 2^86 := by
  have le : q ≤ 2^128 := by rw [hq]; decide
  have cost := WhirAdaptiveStage.numeric q le
  rw [mul_add] at cost
  have small := (ENNReal.add_le_add_iff_left (by finiteness)).mp cost
  refine (add_le_add (add_le_add le_rfl (add_le_add small small))
    (add_le_add (add_le_add le_rfl (WhirForkCache.numeric q le)) le_rfl)).trans ?_
  unfold WhirUniqueScalar.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [hq,window,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]


open WhirPriorScalars (rate)
open WhirProbeRound (total)
open WhirHonestWideReserve (unique rounds)

theorem books (gl gr : ℕ) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    WhirHonestAdaptiveBooks.price window gl gr 19 1 ≤ 1 / 2^120 := by
  unfold WhirHonestAdaptiveBooks.price
  rw [add_assoc]
  refine (add_le_add le_rfl (WhirLiftFreeze.numeric window gl gr (by decide) hl hr)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num [window]

private theorem queries (q : ℕ) (hq : q ≤ window) : WhirProbeSchedule.price q ≤ 7 * 20 / 2^89 + 1 / 2^104 := by
  have h : WhirProbeSchedule.price q ≤ WhirProbeSchedule.price (window) := by
    unfold WhirProbeSchedule.price WhirProbeCache.cost
    gcongr
  refine h.trans ?_
  unfold WhirProbeSchedule.price WhirProbeCache.cost
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [window,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

private theorem probes : WhirProbeBack.cost window ≤ 35 / 2^87 + 1 / 2^102 := by
  refine (add_le_add (queries window le_rfl)
    (add_le_add (unique window (by decide)) (rounds window (by decide)))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_mul]
  norm_num

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1500000 in
theorem combined :
    28 / 2^86 + (WhirHonestMainProtection.cost window + (total window + total window)) +
      rate window 1 + 1 / 2^105 ≤ 1 / 2^80 := by
  rw [WhirHonestMainProtection.split]
  unfold WhirProbePrice.extra
  refine (add_le_add (add_le_add (add_le_add le_rfl (add_le_add (add_le_add probes probes) le_rfl)) le_rfl) le_rfl).trans ?_
  unfold WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost
    WhirSeedPrefix.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [window,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

inductive Window where
  | standard
  | wide

def Window.size : Window → ℕ
  | .standard => window
  | .wide => ceiling

def Window.registry : Window → ENNReal
  | .standard => 27 / 2^86
  | .wide => 3 / 2^81

def Window.checked : Window → ENNReal
  | .standard => 28 / 2^86
  | .wide => 3 / 2^81 + 1 / 2^82

def Window.risk : Window → ENNReal
  | .standard => 1 / 2^80
  | .wide => 1 / 2^78

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEightyPrice
