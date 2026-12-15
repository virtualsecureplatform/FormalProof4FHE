module
public import FormalProof4FHE.HasteBoots.WhirCausalVerifier

@[expose] public section
/-! A command-sensitive rate for the guarded WHIR stages with a
64-bit equation count. Coefficients are in units of 2⁻¹³⁸. -/
namespace FormalProof4FHE.HasteBoots.WhirCommandPrice
open WhirCausalQueries (sumPrice)
open WhirLiftFreeze (cost)
open WhirCausalVerifier (budget)
noncomputable section

def queries (g : ℕ) : ℕ := if g = 18 then 77 else 154

theorem rate {g : ℕ} (grind : g = 17 ∨ g = 18) :
    ENNReal.ofReal (sumPrice g : ℝ) ≤ (queries g : ENNReal) / 2^138 := by
  have h : sumPrice g ≤ (queries g : ℚ) / 2^138 := by
    rcases grind with rfl|rfl <;> decide +kernel
  have r := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at r
  simpa only [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2^138),
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2),ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal r

theorem extraction (q : ℕ) {g : ℕ} (grind : g = 17 ∨ g = 18) :
    WhirCausalExtraction.scaled q g ≤
      1 / 2^369 + (1 / 2^130 + (q : ENNReal) * (queries g / (2 : ENNReal)^138) + 1 / 2^163) :=
  add_le_add le_rfl ((min_le_right _ _).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_right (rate grind) _)) le_rfl))

def ledger (q : ℕ) := WhirGateTransfer.budget q (2^64) + WhirCacheAgreement.risk q +
  (q : ENNReal) * (1 / 2^174) + (q : ENNReal) * (1 / 2^171) + (q : ENNReal) * (1 / 2^133)

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1600000 in
theorem ledger_bound (q : ℕ) (hq : q ≤ 2^46) :
    ledger q ≤ ((q : ENNReal) + 1) * (1057 / 2^138) := by
  let cache := (q : ENNReal) * (2^46 * (2^46 / 2^512))
  have cache_le : WhirCacheAgreement.risk q ≤ cache := by
    unfold WhirCacheAgreement.risk cache
    have hm : max q (2^16) ≤ 2^46 := max_le hq (by decide)
    have h : (q : ENNReal) ≤ 2^46 := by exact_mod_cast hq
    have m : (max q (2^16) : ℕ) ≤ (2 : ENNReal)^46 := by exact_mod_cast hm
    gcongr
  unfold ledger WhirGateTransfer.budget WhirLedgerTransfer.budget WhirBatchBridge.budget
    WhirLedgerCandidates.cost WhirPriorScalars.rate
  apply le_trans (b :=
    WhirBatchBridge.budget q +
      ((WhirPriorScalars.rate q (2^33 * 2^64) + 4 * cache) +
       (WhirPriorScalars.rate q (2^33 * 5) + 4 * cache)) +
      ((WhirPriorScalars.rate q (2^33 * 1) + 4 * cache) +
       (WhirPriorScalars.rate q (2^33 * 3) + 4 * cache)) +
      cache + (q : ENNReal) * (1 / 2^174) + (q : ENNReal) * (1 / 2^171) + (q : ENNReal) * (1 / 2^133))
  · unfold WhirBatchBridge.budget WhirPriorScalars.rate
    gcongr
  unfold WhirBatchBridge.budget WhirPriorScalars.rate
  unfold cache
  have nz : (WhirParameters.goldExt4Size : ENNReal) ≠ 0 :=
    by exact_mod_cast (by decide +kernel : WhirParameters.goldExt4Size ≠ 0)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]
  linarith [Nat.cast_nonneg (α := ℝ) q]

set_option exponentiation.threshold 512 in
theorem stages {q n gl gr g : ℕ} (grind : g = 17 ∨ g = 18)
    (hq : q ≤ 2^46) (hn : n ≤ 2^64) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    budget q n gl gr 19 1 g + (q : ENNReal) * (1 / 2^133) ≤
      ((q : ENNReal) + 2) * ((1057 + queries g) / (2 : ENNReal)^138) := by
  have gate : WhirGateTransfer.budget q n ≤ WhirGateTransfer.budget q (2^64) := by
    unfold WhirGateTransfer.budget WhirLedgerTransfer.budget WhirLedgerCandidates.cost
      WhirPriorScalars.rate
    gcongr
  unfold budget
  rw [add_assoc _ (WhirGkrBooks.risk ..) (cost q gl 19 + cost q gr 19),add_right_comm]
  refine le_trans (b := ledger q + WhirCausalExtraction.scaled q g) ?_ ?_
  · exact add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add gate le_rfl) le_rfl)
      (WhirLiftFreeze.numeric q gl gr (hq.trans (by decide)) hl hr)) le_rfl) le_rfl
  refine (add_le_add (ledger_bound q hq) (extraction q grind)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rcases grind with rfl|rfl <;> norm_num [queries] <;> linarith

end
end FormalProof4FHE.HasteBoots.WhirCommandPrice
