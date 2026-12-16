module
public import FormalProof4FHE.HasteBoots.WhirHonestShortCollector
public import FormalProof4FHE.HasteBoots.WhirHonestScalarCount
import all FormalProof4FHE.HasteBoots.WhirHonestWindowPrice

@[expose] public section
/-! Fit both the collection overrun and the original adaptive checks into the existing bounds. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestShortReserve
open WhirHonestScalarCount (base exactLoss missing tally)
open WhirHonestScalarLoss (loss)
open WhirHonestWindowPrice (price monotone)
open WhirHonestWireBudget (allowance)
open WhirPriorScalars (rate)
open WhirAdaptiveAudit (penalty)
open WhirProbeRound (total)
noncomputable section

theorem eight : loss 8 ≤ 1 / 2^154 := by
  have pos : 0 < base := by decide
  have h : missing 8 * 2^154 ≤ base^8 := by decide +kernel
  rw [← ENNReal.mul_le_mul_iff_left (by positivity : (base : ENNReal)^8 ≠ 0)
    (by finiteness),exactLoss,← tally,mul_comm (1 / 2^154 : ENNReal),← mul_div_assoc,mul_one,
    ENNReal.le_div_iff_mul_le (by left; positivity) (by left; finiteness)]
  exact_mod_cast h

theorem tail (n : ℕ) (small : n ≤ 2^46) : (n : ENNReal) * loss 8 ≤ 1 / 2^108 := by
  have h : (n : ENNReal) ≤ 2^46 := by exact_mod_cast small
  refine (mul_le_mul' h eight).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem output (pow18 : Bool) (b n : ℕ) (hn : b*n ≤ 2^140) :
    price pow18 (2^46) b n + 1 / 2^108 ≤ 1 / 2^81 := by
  have cap := WhirHonestAdaptiveState.reserve (gl := 0) (gr := 0) pow18 (2^46)
    le_rfl (n := 2^94) (by decide) (by decide) (by decide)
  refine (add_le_add ((add_le_add (monotone _ _ _ le_rfl hn) le_rfl).trans le_add_self) ?_).trans cap
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem reports (q : ℕ) (hq : q ≤ 2^46) :
    allowance q (rate q 1) + 1 / 2^108 ≤ 1 / 2^80 := by
  have guess : rate q 1 + 1 / 2^108 ≤ 1 / 2^106 := by
    have h : rate q 1 ≤ rate (2^46) 1 := by unfold rate; gcongr
    refine (add_le_add h le_rfl).trans ?_
    unfold rate
    have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]
  unfold allowance
  let d := rate q 1
  rw [show ((1 / 2^81 + WhirHonestMainProtection.cost q) + penalty q + d) +
      (total q + total q) + 1 / 2^108 = 1 / 2^81 + ((WhirHonestMainProtection.cost q +
        (total q + total q)) + penalty q + (d + 1 / 2^108)) by ac_rfl,
    WhirHonestMainProtection.split]
  exact (add_le_add le_rfl ((add_le_add le_rfl guess).trans
    (WhirHonestScalarAllowance.numeric q hq))).trans WhirRawAudit.half.le

end
end FormalProof4FHE.HasteBoots.WhirHonestShortReserve
