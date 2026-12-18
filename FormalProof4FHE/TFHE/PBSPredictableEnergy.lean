module

public import FormalProof4FHE.TFHE.PBSGateRows

@[expose] public section

/-! A predictable sum with a random sum of squared multipliers.
Compensate each exponential increment before integrating out the
independent primitive draw. No conditioning on the final energy. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Energy
open MeasureTheory ProbabilityTheory Words Projected
open scoped BigOperators ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def mass (x : ℝ) := ENNReal.ofReal (Real.exp x)

theorem step {A D X : Ω → ℝ} {σ : ℝ}
    (ha : Measurable A) (hd : Measurable D) (hx : Measurable X)
    (hi : IndepFun (fun x => (A x, D x)) X μ)
    (hX : HasSubgaussianMGF X (sqProxy σ) μ) :
    (∫⁻ x, mass (A x + D x * X x - σ^2 * (D x)^2 / 2) ∂μ) ≤ ∫⁻ x, mass (A x) ∂μ := by
  let f := fun z : (ℝ × ℝ) × ℝ => mass (z.1.1 + z.1.2 * z.2 - σ^2 * z.1.2^2 / 2)
  have hf : Measurable f := by unfold f mass; fun_prop
  have hh := (indepFun_iff_map_prod_eq_prod_map_map (ha.prodMk hd).aemeasurable
    hx.aemeasurable).mp hi
  rw [← lintegral_map hf ((ha.prodMk hd).prodMk hx), hh, lintegral_prod _ hf.aemeasurable]
  have hg : Measurable (fun a : ℝ × ℝ => mass a.1) := by unfold mass; fun_prop
  rw [← lintegral_map hg (ha.prodMk hd)]
  apply lintegral_mono
  intro a
  change (∫⁻ y, f (a,y) ∂μ.map X) ≤ mass a.1
  have hf' : Measurable (fun y : ℝ => f (a,y)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map hf' hx]
  have he (x : Ω) : f (a,X x) = mass (a.1 - σ^2 * a.2^2 / 2) * mass (a.2 * X x) := by
    unfold f mass
    simp only
    rw [add_sub_right_comm, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [he]
  rw [lintegral_const_mul _ (by unfold mass; fun_prop)]
  have hi' := ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_mul a.2)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hb : (∫⁻ x, mass (a.2 * X x) ∂μ) ≤ mass (σ^2 * a.2^2 / 2) := by
    unfold mass
    rw [← hi']
    exact ENNReal.ofReal_le_ofReal (hX.mgf_le a.2)
  refine (mul_le_mul_right hb _).trans_eq ?_
  unfold mass
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]

def sum (d x : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range k, d i ω * x i ω

def squares (d : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range k, (d i ω)^2

def score (d x : ℕ → Ω → ℝ) (σ t : ℝ) (k : ℕ) (ω : Ω) :=
  t * sum d x k ω - σ^2*t^2*squares d k ω / 2

variable {n : ℕ} {d x : ℕ → Ω → ℝ} {σ : ℝ}

theorem score_meas (hd : ∀ j, Measurable (d j)) (hx : ∀ j, Measurable (x j)) (t : ℝ) (k : ℕ) :
    Measurable (score d x σ t k) := by
  unfold score sum squares
  fun_prop

theorem process (hd : ∀ j, Measurable (d j)) (hx : ∀ j, Measurable (x j))
    (law : ∀ j < n, HasSubgaussianMGF (x j) (sqProxy σ) μ) (t : ℝ)
    (hi : ∀ k < n, IndepFun (fun a => (score d x σ t k a, t * d k a)) (x k) μ) :
    (∫⁻ a, mass (score d x σ t n a) ∂μ) ≤ 1 := by
  suffices ∀ k ≤ n, (∫⁻ a, mass (score d x σ t k a) ∂μ) ≤ 1 from this n le_rfl
  intro k
  induction k with
  | zero => simp [mass, score, sum, squares]
  | succ k ih =>
    intro hk
    have he (a : Ω) : score d x σ t (k+1) a =
        score d x σ t k a + t * d k a * x k a - σ^2 * (t*d k a)^2 / 2 := by
      simp only [score, sum, squares, Finset.sum_range_succ]
      ring
    simp_rw [he]
    exact (step (score_meas hd hx _ _) (measurable_const.mul (hd k)) (hx k)
      (hi k hk) (law k hk)).trans (ih (by omega))

theorem tail (hd : ∀ j, Measurable (d j)) (hx : ∀ j, Measurable (x j))
    (law : ∀ j < n, HasSubgaussianMGF (x j) (sqProxy σ) μ) (t : ℝ)
    (hi : ∀ k < n, IndepFun (fun a => (score d x σ t k a, t * d k a)) (x k) μ) :
    μ.real {a | 45 * Real.log 2 ≤ score d x σ t n a} ≤ 1/2^45 := by
  have hm : Measurable (fun a => mass (score d x σ t n a)) :=
    (score_meas hd hx t n).exp.ennreal_ofReal
  have he : (2:ℝ)^45 = Real.exp (45 * Real.log 2) := by
    rw [show (45:ℝ) = (↑(45:ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have hb := (mul_meas_ge_le_lintegral (μ := μ) hm (ENNReal.ofReal (2^45))).trans
    (process hd hx law t hi)
  have hc := ENNReal.toReal_mono ENNReal.one_ne_top hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at hc
  refine (measureReal_mono ?_).trans ((le_div_iff₀' (by positivity)).mpr hc)
  intro a ha
  apply ENNReal.ofReal_le_ofReal
  rw [he]
  exact Real.exp_le_exp.mpr ha
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Energy
