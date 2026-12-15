module
public import FormalProof4FHE.HasteBoots.WhirProbeAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGuardPrice
open WhirCausalVerifier (budget)
open WhirLiftFreeze (cost)
open WhirProbeNumeric (unique rounds)
open WhirAdaptiveAudit (penalty)
open WhirUniqueScalar (risk)
open WhirProbePrice (extra)
open WhirPriorScalars (rate)
noncomputable section

def stages (q n gl gr g : ℕ) :=
  budget q n gl gr 19 1 g + (q : ENNReal) * (1 / 2^133)

def price (q n gl gr : ℕ) (pow18 : Bool) :=
  stages q n gl gr (if pow18 then 18 else 17) + (extra q + penalty q)

set_option exponentiation.threshold 512 in
theorem compact {q n gl gr g : ℕ} (gcase : g = 17 ∨ g = 18)
    (hq : q ≤ 2^41) (hn : q * n ≤ 2^134) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    stages q n gl gr g ≤ 83 / 2^93 + 1 / 2^(67+g) := by
  unfold stages
  let fees (x y : ℕ) :=
    WhirGateTransfer.budget x y + WhirCacheAgreement.risk x + (x : ENNReal) * (1 / 2^174) +
      (x : ENNReal) * (1 / 2^171) + WhirCausalExtraction.cost g + (x : ENNReal) * (1 / 2^133)
  have cap : fees (2^41) (2^93) ≤ 83 / (2 : ENNReal)^93 + 1 / 2^(67+g) := by
    unfold fees WhirGateTransfer.budget WhirLedgerTransfer.budget WhirBatchBridge.budget
      WhirLedgerCandidates.cost WhirPriorScalars.rate WhirCacheAgreement.risk WhirCausalExtraction.cost
    have nz : (WhirParameters.goldExt4Size : ENNReal) ≠ 0 :=
      by exact_mod_cast (by decide +kernel : WhirParameters.goldExt4Size ≠ 0)
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
      ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
    cases gcase <;> subst g <;> norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]
  have mono : fees q n ≤ fees (2^41) (2^93) := by
    unfold fees WhirGateTransfer.budget WhirLedgerTransfer.budget WhirBatchBridge.budget
      WhirLedgerCandidates.cost WhirPriorScalars.rate WhirCacheAgreement.risk
    have regroup (x y : ℕ) :
        (x : ENNReal) * (↑(2^33 * y : ℕ) / WhirParameters.goldExt4Size) =
          ↑(2^33 * (x * y) : ℕ) / (WhirParameters.goldExt4Size : ENNReal) := by
      rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_left_comm]
    rw [regroup q n,regroup (2^41) (2^93)]
    have joint : q * n ≤ 2^41 * 2^93 := hn
    gcongr
  refine le_trans ?_ (mono.trans cap)
  unfold budget fees
  rw [add_assoc _ (WhirGkrBooks.risk ..) (cost q gl 19 + cost q gr 19)]
  refine add_le_add ?_ le_rfl
  exact add_le_add (add_le_add le_rfl (WhirLiftFreeze.numeric q gl gr (hq.trans (by decide)) hl hr))
    (WhirCausalExtraction.scaled_le q g)

theorem queries (q : ℕ) (hq : q ≤ 2^41) : WhirProbeSchedule.price q ≤ 7 / 2^90 + 1 / 2^110 := by
  have h : WhirProbeSchedule.price q ≤ WhirProbeSchedule.price (2^41) := by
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

theorem probes (q : ℕ) (hq : q ≤ 2^41) : extra q + penalty q ≤ 115 / 2^93 := by
  have bound : WhirProbeBack.cost q ≤ (7 / 2^90 + 1 / 2^110) + (1 / 2^110 + 1 / 2^110) :=
    add_le_add (queries q hq) (add_le_add (unique q (hq.trans (by decide))) (rounds q (hq.trans (by decide))))
  have small : penalty q ≤ penalty (2^41) := by unfold penalty risk; gcongr
  let rest := fun n => (WhirVeilOffsets.cost n + WhirVeilOffsets.cost n) +
    (WhirAuthenticatedChain.cost n + (WhirSeedPrefix.risk n 32 + WhirSeedPrefix.risk n 32))
  have h : rest q ≤ rest (2^41) := by
    unfold rest WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
    gcongr
  refine (add_le_add (add_le_add (add_le_add bound bound) h) small).trans ?_
  unfold rest penalty risk WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

def bits (pow18 : Bool) : ℕ := if pow18 then 84 else 83

/-- Units of 2^-92. The non-grinding costs use at most (83+115)/2 units. -/
def units (pow18 : Bool) : ℕ := if pow18 then 227 else 355

theorem weighted {q n gl gr : ℕ} (pow18 : Bool)
    (hq : q ≤ 2^41) (hn : q * n ≤ 2^134) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    price q n gl gr pow18 ≤ (units pow18 : ENNReal) / 2^92 := by
  refine (add_le_add (compact (g := if pow18 then 18 else 17)
    (by cases pow18 <;> decide) hq hn hl hr) (probes q hq)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  cases pow18 <;> norm_num [units]

theorem tight {q n gl gr : ℕ} (pow18 : Bool)
    (hq : q ≤ 2^41) (hn : q * n ≤ 2^134) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    price q n gl gr pow18 ≤ 1 / 2^(bits pow18) := by
  refine (weighted pow18 hq hn hl hr).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  cases pow18 <;> norm_num [units,bits]

theorem wide {q n gl gr : ℕ} (pow18 : Bool)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    price q n gl gr pow18 ≤ 1 / 2^80 :=
  (add_le_add (WhirCausalVerifier.withStages q (if pow18 then 18 else 17)
    (by cases pow18 <;> decide) hq hn hl hr) (WhirProbeAudit.numeric q hq)).trans WhirRawAudit.half.le

end
end FormalProof4FHE.HasteBoots.WhirGuardPrice
