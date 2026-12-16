module
public import FormalProof4FHE.HasteBoots.WhirHonestWideOutput

@[expose] public section
/-! Price the report checks at the worst-case accepted collection window. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideReserve
open WhirHonestWidePrice (ceiling)
open WhirPriorScalars (rate)
open WhirAdaptiveAudit (penalty)
open WhirProbeRound (total)
noncomputable section

theorem books (gl gr : ℕ) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    WhirHonestAdaptiveBooks.price ceiling gl gr 19 1 ≤ 1 / 2^120 := by
  unfold WhirHonestAdaptiveBooks.price
  rw [add_assoc]
  refine (add_le_add le_rfl (WhirLiftFreeze.numeric ceiling gl gr (by decide) hl hr)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num [ceiling]

open WhirProbeRound (cost shift)
open WhirScalarRoots (price)
open WhirCacheAgreement (risk)
variable (q : ℕ)

private theorem queries (hq : q ≤ ceiling) : WhirProbeSchedule.price q ≤ 7 * 11 / 2^86 + 1 / 2^104 := by
  have h : WhirProbeSchedule.price q ≤ WhirProbeSchedule.price (ceiling) := by
    unfold WhirProbeSchedule.price WhirProbeCache.cost
    gcongr
  refine h.trans ?_
  unfold WhirProbeSchedule.price WhirProbeCache.cost
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [ceiling,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

private theorem unique (hq : q ≤ ceiling) : WhirProbeUnique.cost q ≤ 1 / 2^104 := by
  have h : WhirProbeUnique.cost q ≤ WhirProbeUnique.cost (ceiling) := by
    unfold WhirProbeUnique.cost price risk rate
    gcongr
  refine h.trans ?_
  unfold WhirProbeUnique.cost price risk rate
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [ceiling,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

private theorem fold (hq : q ≤ ceiling) {n b k : ℕ} (hn : n ≤ 6) (hb : b+k ≤ 20) :
    cost q n b k ≤ 1 / 2^108 := by
  have h : cost q n b k ≤ cost (ceiling) 6 19 1 := by
    unfold cost price risk rate
    gcongr
  refine h.trans ?_
  unfold cost price risk rate
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [ceiling,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

private theorem gamma (hq : q ≤ ceiling) {n : ℕ} (hn : n ≤ 5) : shift q n ≤ 1 / 2^108 := by
  have h : shift q n ≤ shift (ceiling) 5 := by
    unfold shift price risk rate
    gcongr
  refine h.trans ?_
  unfold shift price risk rate
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [ceiling,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

private theorem rounds (hq : q ≤ ceiling) : total q ≤ 1 / 2^104 := by
  unfold total
  refine (add_le_add (fold q hq (by decide) (by decide)) (add_le_add (gamma q hq (by decide))
    (add_le_add (fold q hq (by decide) (by decide)) (add_le_add (gamma q hq (by decide))
      (add_le_add (fold q hq (by decide) (by decide)) (add_le_add (gamma q hq (by decide))
        (fold q hq (by decide) (by decide)))))))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num


private theorem probes : WhirProbeBack.cost ceiling ≤ 1 / 2^79 := by
  refine (add_le_add (queries ceiling le_rfl)
    (add_le_add (unique ceiling le_rfl) (rounds ceiling le_rfl))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_mul]
  norm_num

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1500000 in
theorem checks :
    WhirHonestMainProtection.cost ceiling + (total ceiling + total ceiling) +
      penalty ceiling + rate ceiling 1 ≤ 1 / 2^78 + 1 / 2^82 := by
  rw [WhirHonestMainProtection.split]
  unfold WhirProbePrice.extra
  refine (add_le_add (add_le_add (add_le_add (add_le_add probes probes) le_rfl) le_rfl) le_rfl).trans ?_
  unfold penalty WhirUniqueScalar.risk WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost
    WhirSeedPrefix.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [ceiling,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

end
end FormalProof4FHE.HasteBoots.WhirHonestWideReserve
