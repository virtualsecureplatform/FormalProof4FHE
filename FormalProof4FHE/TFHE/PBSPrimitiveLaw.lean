module

public import FormalProof4FHE.TFHE.PBSFreshBlock

@[expose] public section

/-! The fresh masks are specified one 32-bit word at a time. Joint
uniformity and finite averaging follow from these marginal laws and
mutual independence. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Projected
open scoped BigOperators ENNReal

noncomputable section

section Uniform

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

def uniform (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

instance uniform_prob [Nonempty α] : IsProbabilityMeasure (uniform α) where
  measure_univ := by
    rw [uniform, Measure.smul_apply, smul_eq_mul,
      ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem uniform_singleton (x : α) : uniform α {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

theorem uniform_mean (p : α → Prop) :
    (uniform α).real {x | p x} = 𝔼 x, flag (p x) := by
  classical
  let s := Finset.univ.filter p
  have hs : {x | p x} = (↑s : Set α) := by ext; simp [s]
  rw [hs, measureReal_def, uniform, Measure.smul_apply, smul_eq_mul,
    Measure.count_apply_finset, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.expect_eq_sum_div_card]
  simp only [flag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [div_eq_inv_mul]

theorem uniform_pi [Nonempty α] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure.pi (fun _ : ι => uniform α) = uniform (ι → α) := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.pi_singleton, uniform_singleton]
  simp only [uniform_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]

variable {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]

/-- Average a uniform bound with the independent second draw fixed.
No independence is required between events computed from the draws. -/
theorem uniform_bound [Nonempty α] {f : Ω → α} {g : Ω → β}
    (hf : HasLaw f (uniform α) μ) (hg : AEMeasurable g μ) (hi : IndepFun f g μ)
    (event : α → β → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y, (𝔼 x, flag (event x y)) ≤ b) :
    μ.real {ω | event (f ω) (g ω)} ≤ b := by
  let bad := {w : α × β | event w.1 w.2}
  have hm : MeasurableSet bad := (Set.to_countable _).measurableSet
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg).mp hi
  have : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff hg).mpr inferInstance
  change μ.real ((fun ω => (f ω, g ω)) ⁻¹' bad) ≤ b
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hf.aemeasurable.prodMk hg) hm,
    hp, hf.map_eq, Measure.prod_apply_symm hm]
  apply ENNReal.toReal_le_of_le_ofReal hb
  refine le_trans (b := ∫⁻ _ : β, ENNReal.ofReal b ∂μ.map g) ?_ (by simp)
  apply lintegral_mono
  intro y
  rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) hb]
  exact (uniform_mean (fun x => event x y)).le.trans (h y)

end Uniform

/-- One draw for each shared input mask and each bootstrapping-key mask.
There is no draw for an accumulator or a decomposition remainder. -/
abbrev MaskSlot := RoundIdx ⊕ (RoundIdx × Words.Fourier.Row stock × Index)
abbrev Masks := MaskSlot → Word

def splitMasks : Masks ≃ Prefix × RingTape where
  toFun a := (fun i => a (.inl i), fun i z j => a (.inr (i,z,j)))
  invFun u := Sum.elim u.1 (fun v => u.2 v.1 v.2.1 v.2.2)
  left_inv a := by funext i; cases i <;> rfl
  right_inv _ := rfl

def instantiate (s : Setup stock) (a : Masks) : Setup stock :=
  withRing (withPrefix s (splitMasks a).1) (splitMasks a).2

theorem mask_mean (s : Setup stock) (f : Setup stock → ℝ) :
    (𝔼 a, f (instantiate s a)) = 𝔼 v, 𝔼 R, f (withRing (withPrefix s v) R) := by
  have h := Fintype.expect_equiv splitMasks (fun a => f (instantiate s a))
    (fun u => f (withRing (withPrefix s u.1) u.2)) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product] at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure MaskSource (μ : Measure Ω) where
  draw : Ω → Masks
  law : ∀ k, HasLaw (fun ω => draw ω k) (uniform Word) μ
  independent : iIndepFun (fun k ω => draw ω k) μ

theorem MaskSource.joint (m : MaskSource μ) : HasLaw m.draw (uniform Masks) μ := by
  have hm (k : MaskSlot) := (m.law k).aemeasurable
  refine ⟨aemeasurable_pi_iff.mpr hm, ?_⟩
  rw [m.independent.map_fun_eq_pi_map hm, ← uniform_pi]
  exact congrArg Measure.pi (funext fun k => (m.law k).map_eq)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
