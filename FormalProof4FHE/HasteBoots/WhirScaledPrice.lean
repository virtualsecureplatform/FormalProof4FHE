module
public import FormalProof4FHE.HasteBoots.WhirCommandPrice
public import FormalProof4FHE.HasteBoots.WhirGuardPrice

@[expose] public section
/-! An integer price for a guarded case with a 64-bit ledger count.
One unit is 2⁻¹³⁸. Keep the constant probe allowance separate from
the terms that scale with the command count. -/
namespace FormalProof4FHE.HasteBoots.WhirScaledPrice
open WhirProbeNumeric (unique rounds)
open WhirAdaptiveAudit (penalty)
open WhirProbePrice (extra)
open WhirPriorScalars (rate)
open WhirCommandPrice (queries)
noncomputable section

def rest (q : ℕ) := (WhirVeilOffsets.cost q + WhirVeilOffsets.cost q) +
    (WhirAuthenticatedChain.cost q + (WhirSeedPrefix.risk q 32 + WhirSeedPrefix.risk q 32))

set_option exponentiation.threshold 512 in
theorem tiny (q : ℕ) (hq : q ≤ 2^46) :
    6 * WhirProbeCache.cost q + (rest q + WhirUniqueScalar.risk q) ≤ 1 / 2^110 := by
  have mono : 6 * WhirProbeCache.cost q + (rest q + WhirUniqueScalar.risk q) ≤
      6 * WhirProbeCache.cost (2^46) + (rest (2^46) + WhirUniqueScalar.risk (2^46)) := by
    unfold WhirProbeCache.cost rest WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost
      WhirSeedPrefix.risk WhirUniqueScalar.risk
    gcongr
  refine mono.trans ?_
  unfold WhirProbeCache.cost rest WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost
    WhirSeedPrefix.risk WhirUniqueScalar.risk
  have nz : (WhirParameters.goldExt4Size : ENNReal) ≠ 0 :=
    by exact_mod_cast (by decide +kernel : WhirParameters.goldExt4Size ≠ 0)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem probes (q : ℕ) (hq : q ≤ 2^46) :
    extra q + penalty q ≤ ((q : ENNReal) + 2) * (1809 / 2^138) + 7 / 2^110 := by
  have cache : 6 * WhirProbeCache.cost q ≤ 1 / 2^110 :=
    le_self_add.trans (tiny q hq)
  have other : rest q + WhirUniqueScalar.risk q ≤ 1 / 2^110 :=
    le_add_self.trans (tiny q hq)
  have back : WhirProbeBack.cost q ≤
      (1 / 2^110 + ((q+1 : ℕ) : ENNReal) * (7 / 2^131)) + (1 / 2^110 + 1 / 2^110) :=
    add_le_add (add_le_add cache le_rfl) (add_le_add (unique q hq) (rounds q hq))
  let tail := ((q : ENNReal) * (1 / 2^254) + q * (1 / 2^254)) +
    (q * (1 / 2^135 + 1 / 2^140) + q * (1 / 2^135 + 1 / 2^140))
  change (WhirProbeBack.cost q + WhirProbeBack.cost q + rest q) +
    (WhirUniqueScalar.risk q + tail) ≤ _
  rw [← add_assoc,add_assoc (_ + _) (rest q)]
  refine (add_le_add (add_le_add (add_le_add back back) other) le_rfl).trans ?_
  unfold tail
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) q]

def slope (pow18 : Bool) : ℕ := if pow18 then 2943 else 3020

def units (q : ℕ) (pow18 : Bool) := (q + 2) * slope pow18 + 7 * 2^28

theorem price {q n gl gr : ℕ} (pow18 : Bool)
    (hq : q ≤ 2^46) (hn : n ≤ 2^64) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    WhirGuardPrice.price q n gl gr pow18 ≤ (units q pow18 : ENNReal) / 2^138 := by
  refine (add_le_add (WhirCommandPrice.stages (g := if pow18 then 18 else 17)
    (by cases pow18 <;> decide) hq hn hl hr) (probes q hq)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  cases pow18 <;> norm_num [units,slope,queries] <;> linarith

end
end FormalProof4FHE.HasteBoots.WhirScaledPrice
