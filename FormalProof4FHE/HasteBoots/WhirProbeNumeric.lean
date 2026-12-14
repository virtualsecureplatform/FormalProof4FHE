module
public import FormalProof4FHE.HasteBoots.WhirProbeRound
public import FormalProof4FHE.HasteBoots.WhirProbeUnique
public import FormalProof4FHE.HasteBoots.WhirProbeSchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeNumeric
noncomputable section
open WhirPriorScalars (rate)
open WhirProbeRound (total cost shift)
open WhirScalarRoots (price)
open WhirCacheAgreement (risk)

variable (q : ℕ)

theorem queries (hq : q ≤ 2^46) : WhirProbeSchedule.price q ≤ 7 / 2^85 + 1 / 2^110 := by
  have h : WhirProbeSchedule.price q ≤ WhirProbeSchedule.price (2^46) := by
    unfold WhirProbeSchedule.price WhirProbeCache.cost
    gcongr
  refine h.trans ?_
  unfold WhirProbeSchedule.price WhirProbeCache.cost
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

theorem unique (hq : q ≤ 2^46) : WhirProbeUnique.cost q ≤ 1 / 2^110 := by
  have h : WhirProbeUnique.cost q ≤ WhirProbeUnique.cost (2^46) := by
    unfold WhirProbeUnique.cost price risk rate
    gcongr
  refine h.trans ?_
  unfold WhirProbeUnique.cost price risk rate
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

theorem fold (hq : q ≤ 2^46) {n b k : ℕ} (hn : n ≤ 6) (hb : b+k ≤ 20) :
    cost q n b k ≤ 1 / 2^114 := by
  have h : cost q n b k ≤ cost (2^46) 6 19 1 := by
    unfold cost price risk rate
    gcongr
  refine h.trans ?_
  unfold cost price risk rate
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

theorem gamma (hq : q ≤ 2^46) {n : ℕ} (hn : n ≤ 5) : shift q n ≤ 1 / 2^114 := by
  have h : shift q n ≤ shift (2^46) 5 := by
    unfold shift price risk rate
    gcongr
  refine h.trans ?_
  unfold shift price risk rate
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime,WhirOodBinding.cap,max_def]

theorem rounds (hq : q ≤ 2^46) : total q ≤ 1 / 2^110 := by
  unfold total
  refine (add_le_add (fold q hq (by decide) (by decide)) (add_le_add (gamma q hq (by decide))
    (add_le_add (fold q hq (by decide) (by decide)) (add_le_add (gamma q hq (by decide))
      (add_le_add (fold q hq (by decide) (by decide)) (add_le_add (gamma q hq (by decide))
        (fold q hq (by decide) (by decide)))))))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirProbeNumeric
