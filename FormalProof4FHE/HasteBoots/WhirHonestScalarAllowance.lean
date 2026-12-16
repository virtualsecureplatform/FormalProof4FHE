module
public import FormalProof4FHE.HasteBoots.WhirHonestWireBudget
public import FormalProof4FHE.HasteBoots.WhirHonestScalarTail

@[expose] public section
/-! Keep the sampling term inside the existing report allowance by rounding only once. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarAllowance
open WhirProbeNumeric (queries unique rounds)
open WhirProbePrice (extra)
open WhirAdaptiveAudit (penalty)
open WhirPriorScalars (rate)
open WhirUniqueScalar (risk)
open WhirHonestScalarLoss (loss)
open WhirHonestWireBudget (allowance)
open WhirProbeRound (total)
noncomputable section

theorem numeric (q : ℕ) (hq : q ≤ 2^46) : extra q + penalty q + 1 / 2^106 ≤ 1 / 2^81 := by
  have bound : WhirProbeBack.cost q ≤ (7 / 2^85 + 1 / 2^110) + (1 / 2^110 + 1 / 2^110) :=
    add_le_add (queries q hq) (add_le_add (unique q hq) (rounds q hq))
  have small : penalty q ≤ penalty (2^46) := by unfold penalty risk; gcongr
  let rest := fun n => (WhirVeilOffsets.cost n + WhirVeilOffsets.cost n) +
    (WhirAuthenticatedChain.cost n + (WhirSeedPrefix.risk n 32 + WhirSeedPrefix.risk n 32))
  have h : rest q ≤ rest (2^46) := by
    unfold rest WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
    gcongr
  refine (add_le_add (add_le_add (add_le_add (add_le_add bound bound) h) small) le_rfl).trans ?_
  unfold rest penalty risk WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem sampling (m fuel : ℕ) (small : m ≤ 2^46) (enough : 8 ≤ fuel) :
    (m : ENNReal) * loss fuel ≤ 1 / 2^106 := by
  have h : (m : ENNReal) ≤ 2^46 := by exact_mod_cast small
  refine (mul_le_mul' h (WhirHonestScalarTail.eight _ enough)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem price (q m fuel : ℕ) (hq : q ≤ 2^46) (hm : m ≤ q) (enough : 8 ≤ fuel) :
    allowance q ((m : ENNReal) * loss fuel) ≤ 1 / 2^80 := by
  unfold allowance
  let d := (m : ENNReal) * loss fuel
  rw [show ((1 / 2^81 + WhirHonestMainProtection.cost q) + penalty q + d) +
      (total q + total q) = 1 / 2^81 + ((WhirHonestMainProtection.cost q +
        (total q + total q)) + penalty q + d) by ac_rfl,
    WhirHonestMainProtection.split]
  exact (add_le_add le_rfl ((add_le_add le_rfl (sampling m fuel (hm.trans hq) enough)).trans
    (numeric q hq))).trans WhirRawAudit.half.le

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarAllowance
