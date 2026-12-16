module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarLoss

@[expose] public section
/-! Rejection tails for the shared budget of one quartic WHIR challenge. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarTail
open NativeFields (goldilocksModulus)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
open BudgetedUniformSequence (mass completion_eq_mass)
open CanonicalCoefficientVector (scalar scalar_law completion)
open WhirHonestScalarLoss (loss)
open scoped Classical
noncomputable section

/-- Failure to collect n coefficients in f trials needs at least k rejections
when k + n ≤ f + 1. Both branches consume one trial. -/
theorem tail (r a : ENNReal) (total : r + a = 1) (f n k : ℕ) (h : k+n ≤ f+1) :
    1 ≤ 2^f * r^k + mass r a f n := by
  induction f generalizing n k with
  | zero =>
    cases n with
    | zero => simp [mass]
    | succ n =>
      have : k = 0 := by omega
      simp [this,mass]
  | succ f ih =>
    cases n with
    | zero => simp [mass]
    | succ n =>
      cases k with
      | zero =>
        rw [pow_zero,mul_one]
        exact (one_le_pow₀ (by norm_num : (1 : ENNReal) ≤ 2)).trans le_self_add
      | succ k =>
        have ha : a ≤ 1 := total ▸ (show a ≤ r + a from le_add_self)
        have hr := ih (n+1) k (by omega)
        have hs := ih n (k+1) (by omega)
        calc
          1 = r * 1 + a * 1 := by rw [mul_one,mul_one,total]
          _ ≤ r * (2^f * r^k + mass r a f (n+1)) + a * (2^f * r^(k+1) + mass r a f n) :=
            add_le_add (mul_le_mul' le_rfl hr) (mul_le_mul' le_rfl hs)
          _ ≤ r * (2^f * r^k) + r * mass r a f (n+1) +
              (2^f * r^(k+1) + a * mass r a f n) := by
            rw [mul_add,mul_add]
            exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_left' ha) le_rfl)
          _ = _ := by rw [mass,pow_succ,pow_succ]; ring

private theorem split (p : ℕ) :
    Pr{let x ← scalar p 1}[x = none] + completion p 1 = 1 := by
  unfold scalar completion
  rw [prEvent_map]
  have h := prEvent_add_prEvent_not (CanonicalByteSampler.runPrefix p 1) (fun r => r.1 = none)
  rw [measure_univ] at h
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) h
  · apply prEvent_congr
    intro r
    cases r.1 <;> simp
  · apply prEvent_congr
    intro r
    cases r.1 <;> simp

private theorem reject (p : ℕ) :
    Pr{let x ← scalar p 1}[x = none] = RejectionSampling.reject (CanonicalByteSampler.accepted p) := by
  unfold scalar
  rw [prEvent_map,CanonicalByteSampler.runPrefix_eq]
  simpa only [Option.map_eq_none_iff,pow_one] using
    RejectionSampling.suspended_probability (CanonicalByteSampler.accepted p) 1

private theorem word :
    RejectionSampling.reject (CanonicalByteSampler.accepted goldilocksModulus) ≤ 1/2^32 := by
  let p := goldilocksModulus
  have hit : 1 - RejectionSampling.reject (CanonicalByteSampler.accepted p) =
      (p : ENNReal) / (2 ^ CanonicalByteSampler.bits p : ℕ) := by
    rw [RejectionSampling.one_sub_reject]
    simpa only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] using
      CanonicalByteSampler.hit_fraction p (by unfold p; decide +kernel) (fun _ => True)
  have bits : CanonicalByteSampler.bits p = 64 := by unfold p; decide +kernel
  rw [bits] at hit
  rw [← ENNReal.sub_sub_cancel (by simp) (show RejectionSampling.reject
    (CanonicalByteSampler.accepted p) ≤ 1 from prEvent_le_one _),hit]
  apply tsub_le_iff_right.mpr
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  norm_num [p,goldilocksModulus]

theorem bound (fuel k : ℕ) (enough : k+4 ≤ fuel+1) :
    loss fuel ≤ 2^fuel * (1/2^32)^k := by
  unfold loss
  rw [completion_eq_mass _ _ (scalar_law goldilocksModulus (by decide +kernel) 1)]
  have h := tail _ _ (split goldilocksModulus) fuel 4 k enough
  apply (tsub_le_iff_right.mpr h).trans
  rw [reject]
  exact mul_le_mul' le_rfl (pow_le_pow_left' word k)

theorem eight (fuel : ℕ) (enough : 8 ≤ fuel) : loss fuel ≤ 1/2^152 := by
  have mono := BudgetedUniformSequence.completion_monotone _ _
    (scalar_law goldilocksModulus (by decide +kernel) 1) 4 enough
  refine (tsub_le_tsub_left mono 1).trans ((bound 8 5 (by decide)).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarTail
