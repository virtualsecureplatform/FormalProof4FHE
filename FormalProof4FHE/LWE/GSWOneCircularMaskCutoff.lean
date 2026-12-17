import FormalProof4FHE.LWE.GSWOneCircularMaskVariance

/-! # A rank-independent cutoff for the quadratic changes of any stored-key observer -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
open Restriction Prediction GSWSampling Tangent.Clique

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (L : Masks q n (errorCount g n p))
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "R" => row g p χ D L
local notation "I" => (Bits n × V)
local notation "U" => imageSpace g p χ D L

theorem total_eq :
    total g p χ D L / 4 =
      𝔼 A : Mat, 𝔼 s : Bits n, 𝔼 x : V,
        (smooth g p χ D A (x + missing g p L s) - smooth g p χ D A x)^2 := by
  let F := fun A : Mat ↦ ‖R A‖^2 / (Fintype.card I : ℝ) / 4
  have he : total g p χ D L / 4 = 𝔼 A, F A := by
    simp only [total, F, div_eq_mul_inv, ← Finset.expect_mul]
  rw [he]
  refine Fintype.expect_equiv (Equiv.subRight L) _ _ fun A ↦ ?_
  unfold F
  change ‖(R A).val‖^2 / _ / 4 = _
  rw [show (Equiv.subRight L) A = A-L from rfl, PiLp.norm_sq_eq_of_L2, ← Finset.expect_product (f := fun i : I ↦
    (smooth g p χ D (A-L) (i.2 + missing g p L i.1) - smooth g p χ D (A-L) i.2)^2),
    Finset.univ_product_univ, Fintype.expect_eq_sum_div_card]
  rw [div_right_comm, Finset.sum_div]
  refine congrArg (· / (Fintype.card I : ℝ)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  change ((2 * smooth g p χ D (A-L) (i.2 + missing g p L i.1) - 1) -
    (2 * smooth g p χ D (A-L) i.2 - 1))^2 / 4 = _
  ring

theorem total_le : total g p χ D L / 4 ≤ 1 := by
  rw [total_eq]
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦
    Finset.expect_le Finset.univ_nonempty fun s _ ↦
      Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
  have hu (y : V) : smooth g p χ D A y ≤ 1 := by
    change _ ≤ (1:ℝ≥0∞).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  have hl (y : V) : 0 ≤ smooth g p χ D A y := ENNReal.toReal_nonneg
  nlinarith [hu x, hl x, hu (x + missing g p L s), hl (x + missing g p L s)]

variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (imageSpace g p χ D L))

local notation "P" => power g p χ D L
local notation "C" => component g p χ D L

noncomputable def smallSum (k : ℕ) :=
  (∑ i, if P (b i) * 2^n < (4:ℝ) * 2^k then C (b i) else 0) / 2

theorem cutoff (k : ℕ) :
    |Direct.curve g p χ D ∅ - 2 * gap g p χ D L - smallSum g p χ D L b k| ≤
      Real.sqrt ((1/2:ℝ)^k) := by
  let t := Real.sqrt ((1/2:ℝ)^k)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : t^2 * 2^k = 1 := by
    unfold t
    rw [Real.sq_sqrt (by positivity), div_pow, one_pow,
      div_mul_cancel₀ _ (by positivity)]
  have hp (u : U) : 0 ≤ P u := div_nonneg
    (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have h (i : ι) :
      |C (b i) - (if P (b i) * 2^n < (4:ℝ) * 2^k then C (b i) else 0)| ≤
        P (b i) * (t/2) := by
    split
    · rw [sub_self, abs_zero]
      exact mul_nonneg (hp _) (by positivity)
    next hi =>
      rw [sub_zero]
      apply le_of_sq_le_sq _ (mul_nonneg (hp _) (by positivity))
      rw [sq_abs]
      refine (direction g p χ D L _ (b.orthonormal.norm_eq_one i)).trans ?_
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
      have hl := mul_le_mul_of_nonneg_left (le_of_not_gt hi)
        (mul_nonneg (hp (b i)) (sq_nonneg t))
      nlinarith only [hl, congrArg (fun z ↦ P (b i) * z) he]
  rw [smallSum, ← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),
    ← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul]
  simp only [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [mul_sub, expand g p χ D L b, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans ?_)
  rw [← Finset.sum_mul, parseval]
  change _ ≤ 2 * t
  nlinarith [mul_le_mul_of_nonneg_right (total_le g p χ D L) ht]

/-- Retain only intermediate powers. Both cutoffs are analysis-only. -/
noncomputable def middle (k : ℕ) :=
  (∑ i, if P (b i) * 2^n < (4:ℝ) * 2^k ∧
      4 * 2^n < P (b i) * (Fintype.card ι : ℝ)^2 * 2^k then C (b i) else 0) / 2

theorem tiny (k : ℕ) :
    |smallSum g p χ D L b k - middle g p χ D L b k| ≤ Real.sqrt ((1/2:ℝ)^k) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [smallSum, middle]
  | inr h =>
    let t := Real.sqrt ((1/2:ℝ)^k)
    let d : ℝ := Fintype.card ι
    have hd : 0 < d := by unfold d; positivity
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have he : t^2 * 2^k = 1 := by
      unfold t
      rw [Real.sq_sqrt (by positivity), div_pow, one_pow, div_mul_cancel₀ _ (by positivity)]
    have hc (i : ι) (hi : P (b i) * d^2 * 2^k ≤ 4 * 2^n) : |C (b i)| ≤ 2*t/d := by
      rw [le_div_iff₀ hd]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, sq_abs, mul_pow]
      have hm := direction g p χ D L _ (b.orthonormal.norm_eq_one i)
      rw [le_div_iff₀ (by positivity)] at hm
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n * 2^k)
      nlinarith only [hi, mul_le_mul_of_nonneg_right hm
        (by positivity : 0 ≤ d^2 * 2^k), congrArg (fun z ↦ 2^n * z) he]
    rw [smallSum, middle, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ (by norm_num : (0:ℝ) < 2), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ 2*t/d) fun i _ ↦ ?_).trans_eq ?_
    · by_cases ha : P (b i) * 2^n < (4:ℝ) * 2^k
      · simp only [ha, ite_true, true_and]
        split
        · rw [sub_self, abs_zero]; positivity
        next hsmall => rw [sub_zero]; exact hc i (le_of_not_gt hsmall)
      simp only [ha, ite_false, false_and, sub_self, abs_zero]
      positivity
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change d * (2*t/d) = t*2
    rw [mul_div_cancel₀ _ hd.ne', mul_comm]

theorem band (k : ℕ) :
    |Direct.curve g p χ D ∅ - 2 * gap g p χ D L - middle g p χ D L b k| ≤
      Real.sqrt ((1/2:ℝ)^k) + Real.sqrt ((1/2:ℝ)^k) :=
  (abs_sub_le _ (smallSum g p χ D L b k) _).trans
    (add_le_add (cutoff g p χ D L b k) (tiny g p χ D L b k))

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
