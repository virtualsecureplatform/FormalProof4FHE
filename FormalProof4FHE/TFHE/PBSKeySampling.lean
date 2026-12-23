module

public import FormalProof4FHE.TFHE.PBSStockExperiment

@[expose] public section

/-! Hamming weight bounds for the stock shared secret. Only primitive
binary and ternary secret draws enter this estimate. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Projected
open scoped BigOperators

noncomputable section

section Hoeffding

variable {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Independent draws of a bit-valued statistic on a finite alphabet. -/
theorem count_mgf (n : ℕ) (f : α → ℕ) (h : ∀ a, f a ≤ 1)
    (m : ℝ) (hm : (∑ a, (f a:ℝ)) / Fintype.card α = m) :
    HasSubgaussianMGF (fun v : Fin n → α => ((∑ i, f (v i) : ℕ):ℝ) - n*m)
      (n * (1/2)^2) (uniform (Fin n → α)) := by
  let μ := uniform (Fin n → α)
  have he : HasLaw id (Measure.pi fun _ : Fin n => uniform α) μ := by
    rw [uniform_pi]
    exact HasLaw.id
  let X (i : Fin n) (v : Fin n → α) := (f (v i):ℝ)
  have hX (i : Fin n) : (∫ v, X i v ∂μ) = m := by
    have hj := (coords he).1 i
    have hi : (∫ v, X i v ∂μ) = ∫ a, (f a:ℝ) ∂uniform α :=
      hj.integral_comp (measurable_of_countable (fun a => (f a:ℝ))).aestronglyMeasurable
    rw [hi, uniform, integral_smul_measure, integral_count, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, ← div_eq_inv_mul]
    exact hm
  have hI := (coords he).2.comp (fun i a => (f a:ℝ) - ∫ v, X i v ∂μ)
    (fun _ => measurable_of_countable _)
  have hB (i : Fin n) : ∀ᵐ v ∂μ, X i v ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards with v
    exact ⟨Nat.cast_nonneg _, by unfold X; exact_mod_cast h (v i)⟩
  have hb := HasSubgaussianMGF.sum_of_iIndepFun hI
    (s := Finset.univ) (c := fun _ => (‖(1:ℝ) - 0‖₊ / 2)^2)
    (fun i _ => hasSubgaussianMGF_of_mem_Icc
      (measurable_of_countable (X i)).aemeasurable (hB i))
  simpa only [Function.comp_apply, id_eq, hX, Nat.cast_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero, nnnorm_one]
    using hb

theorem uniform_prod {β : Type} [Fintype β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] : uniform (α × β) = (uniform α).prod (uniform β) := by
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  rw [uniform_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniform_singleton, uniform_singleton, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
  all_goals simp

end Hoeffding

abbrev BinaryKey := RoundIdx → Bool
abbrev TernaryKey := Suffix → Fin 3

def ternaryWeight (v : TernaryKey) : ℕ := ∑ i, ((v i).val - 1 : ℤ).natAbs

def lowDeviation (v : BinaryKey) : ℝ := (lowWeight v:ℝ) - 315
def suffixDeviation (v : TernaryKey) : ℝ := (ternaryWeight v:ℝ) - 788/3

theorem low_mgf_key :
    HasSubgaussianMGF lowDeviation (630 * (1/2)^2) (uniform BinaryKey) := by
  have h := count_mgf stock.n (fun x => (selector x).natAbs)
    (by intro x; cases x <;> decide) (1/2) (by norm_num [Fintype.sum_bool, selector])
  simp only [show stock.n = 630 from rfl, Nat.cast_ofNat, show (630:ℝ)*(1/2) = 315 by norm_num] at h
  exact h

theorem suffix_mgf_key :
    HasSubgaussianMGF suffixDeviation (394 * (1/2)^2) (uniform TernaryKey) := by
  have h := count_mgf (switched stock) (fun x : Fin 3 => (x.val - 1:ℤ).natAbs)
    (by decide +kernel) (2/3) (by norm_num [Fin.sum_univ_succ])
  simp only [show switched stock = 394 from rfl, Nat.cast_ofNat,
    show (394:ℝ)*(2/3) = 788/3 by norm_num] at h
  exact h

theorem binary_tail :
    (𝔼 k : BinaryKey, flag (413 < lowWeight k)) ≤ 1/2^44 := by
  rw [← uniform_mean]
  refine (measureReal_mono ?_).trans ((low_mgf_key.measure_ge_le
    (show (0:ℝ) ≤ 99 by norm_num)).trans ?_)
  · intro v hv
    have h : (414:ℝ) ≤ lowWeight v := by exact_mod_cast (show 414 ≤ lowWeight v from hv)
    change 99 ≤ lowDeviation v
    unfold lowDeviation
    linarith
  · rw [show (2:ℝ)^44 = Real.exp ((44:ℕ)*Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)],
      one_div (Real.exp _), ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith [Real.log_two_lt_d9]

/-- Bound the weight of the full key directly. The two subkeys are
independent, while the low and full Hamming weights share 630 terms. -/
theorem high_tail :
    (𝔼 x : BinaryKey, 𝔼 y : TernaryKey, flag (703 < lowWeight x + ternaryWeight y)) ≤ 1/2^44 := by
  let μ := (uniform BinaryKey).prod (uniform TernaryKey)
  have hi : IndepFun Prod.fst Prod.snd μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
    exact Measure.map_id
  have hx : HasSubgaussianMGF (lowDeviation ∘ Prod.fst) (630 * (1/2)^2) μ := by
    apply HasSubgaussianMGF.of_map measurable_fst.aemeasurable
    rw [measurePreserving_fst.map_eq]
    exact low_mgf_key
  have hy : HasSubgaussianMGF (suffixDeviation ∘ Prod.snd) (394 * (1/2)^2) μ := by
    apply HasSubgaussianMGF.of_map measurable_snd.aemeasurable
    rw [measurePreserving_snd.map_eq]
    exact suffix_mgf_key
  have h := hx.add_of_indepFun hy
    (hi.comp (measurable_of_countable _) (measurable_of_countable _))
  have he := uniform_mean (fun v : BinaryKey × TernaryKey =>
    703 < lowWeight v.1 + ternaryWeight v.2)
  rw [uniform_prod, ← Finset.univ_product_univ, Finset.expect_product] at he
  rw [← he]
  refine (measureReal_mono ?_).trans ((h.measure_ge_le
    (show (0:ℝ) ≤ 379/3 by norm_num)).trans ?_)
  · intro v hv
    have hv' := (Nat.cast_le (α := ℝ)).mpr (show 704 ≤ lowWeight v.1 + ternaryWeight v.2 from hv)
    push_cast at hv'
    change 379/3 ≤ lowDeviation v.1 + suffixDeviation v.2
    unfold lowDeviation suffixDeviation
    linarith
  · rw [show (2:ℝ)^44 = Real.exp ((44:ℕ)*Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)],
      one_div (Real.exp _), ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith [Real.log_two_lt_d9]

theorem key_tail :
    (uniform Base).real {b | ¬ FitsKey Gates.sampled (baseSetup b)} ≤ 1/2^43 := by
  rw [uniform_mean]
  refine le_trans (b := 𝔼 b : Base, (flag (413 < lowWeight b.1) +
    flag (703 < lowWeight b.1 + ternaryWeight b.2.1))) ?_ ?_
  · apply Finset.expect_le_expect
    intro b _
    apply flag_union
    intro h
    by_contra! hn
    apply h
    refine ⟨hn.1, ?_⟩
    rw [high_split]
    exact hn.2
  rw [Finset.expect_add_distrib]
  have h₀ : (𝔼 b : Base, flag (413 < lowWeight b.1)) ≤ 1/2^44 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simpa only [Fintype.expect_const] using binary_tail
  have h₁ : (𝔼 b : Base, flag (703 < lowWeight b.1 + ternaryWeight b.2.1)) ≤ 1/2^44 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    have he (x : BinaryKey) :
        (𝔼 y : TernaryKey × (Suffix → Word) × SwitchMasks,
          flag (703 < lowWeight x + ternaryWeight y.1)) =
        𝔼 v : TernaryKey, flag (703 < lowWeight x + ternaryWeight v) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Fintype.expect_const]
    simp_rw [he]
    exact high_tail
  exact (add_le_add h₀ h₁).trans (by norm_num)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
