import FormalProof4FHE.LWE.GSWOneCircularBodyGridFamily

/-! # Repeated signed erasures on the original key -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BodyGrid.Power
open GSWSampling Extrapolate Interaction

variable {N : ℕ} [NeZero N]

def run {α : Type} (T : Groups N → α → ProbComp Bool) :
    ℕ → Groups N → α → ProbComp Bool
  | 0, S => T S
  | t+1, S => draw fun i ↦ signed 0 (run T t S) (run T t (insert i S))

noncomputable def rate (U : Groups N) := (U.card : ℝ) / N

theorem rate_le (U : Groups N) : rate U ≤ 1 := by
  exact (div_le_one (by exact_mod_cast NeZero.pos N : (0:ℝ) < N)).mpr (by exact_mod_cast
    (show U.card ≤ N by simpa using Finset.card_le_univ U))

omit [NeZero N] in
theorem step (U S : Groups N) :
    (∑ i, (Sides.avoid U S - Sides.avoid U (insert i S))) / N =
      Sides.avoid U S * rate U := by
  have he (i : Fin N) : Sides.avoid U S - Sides.avoid U (insert i S) =
      if i ∈ U then Sides.avoid U S else 0 := by
    have hu : U ⊆ (insert i S)ᶜ ↔ U ⊆ Sᶜ ∧ i ∉ U := by
      simp only [Finset.subset_iff, Finset.mem_compl, Finset.mem_insert]
      grind
    simp only [Sides.avoid, monomialAt, hu]
    split_ifs <;> simp_all
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, rate, ← mul_div_assoc, mul_comm]

section
variable {α β ι : Type} [Fintype ι] (X Y : ProbComp α) (Z W : ProbComp β)
  (T : Groups N → α → ProbComp Bool) (V : Groups N → β → ProbComp Bool)
  (f : ι → ℝ) (U : ι → Groups N) (a : ℝ)

theorem law (he : ∀ S, delta X Y (T S) - delta Z W (V S) =
    (∑ A, f A * Sides.avoid (U A) S) - if S = ∅ then a else 0)
    (t : ℕ) (S : Groups N) :
    (2:ℝ)^t * (delta X Y (run T t S) - delta Z W (run V t S)) =
      (∑ A, f A * rate (U A)^t * Sides.avoid (U A) S) - if S = ∅ then a else 0 := by
  induction t generalizing S with
  | zero => simpa [run] using he S
  | succ t ih =>
    have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [run, run, delta_draw, delta_draw, ← sub_div, ← Finset.sum_sub_distrib,
      ← mul_div_assoc, Finset.mul_sum]
    have h (i : Fin N) :
        (2:ℝ)^(t+1) * (delta X Y (signed 0 (run T t S) (run T t (insert i S))) -
          delta Z W (signed 0 (run V t S) (run V t (insert i S)))) =
        (∑ A, f A * rate (U A)^t *
          (Sides.avoid (U A) S - Sides.avoid (U A) (insert i S))) -
          if S = ∅ then a else 0 := by
      rw [delta_signed, delta_signed, pow_zero, one_mul, one_mul, pow_succ]
      have hi := ih (insert i S)
      rw [ite_eq_right (Finset.insert_nonempty i S).ne_empty, sub_zero] at hi
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith [ih S]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      sub_div, mul_div_cancel_left₀ _ hn, Finset.sum_comm, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc, step, pow_succ]
    ring

end


variable {q n d l : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Fin N → Fin d ⊕ Fin l ≃ Fin n) (D : Observer g n p)
  (base : Sketch.Mask q n (errorCount g n p) → Sketch.Vec q (errorCount g n p))
  (χ : ProbComp (ZMod q)) (t : ℕ)
local notation "M" => errorCount g n p
local notation "F" => profile g p D base χ
local notation "U" => touched g p E
local notation "L" => left g p E D base
local notation "R" => right g p E D base
local notation "δ" => diff (n := n) g p χ

noncomputable def moment :=
  ∑ A, coeff F A * rate (U A)^t

theorem identity :
    (2:ℝ)^t * (δ (run L t ∅) - δ (run R t ∅)) = moment g p E D base χ t - F Finset.univ := by
  have he (S : Groups N) : δ (L S) - δ (R S) =
      (∑ A, coeff F A * Sides.avoid (U A) S) - if S = ∅ then F Finset.univ else 0 := by
    rw [show (∑ A, coeff F A * Sides.avoid (U A) S) = F (retain g p E S) by
      rw [Interaction.expand F (retain g p E S)]; simp only [separate]]
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      simp [left, right, diff, delta, score, retain]
    rw [ite_eq_right h.ne_empty, sub_zero, branch g p E D base χ S h]
  have hh := law _ _ _ _ L R (coeff F) U (F Finset.univ) he t ∅
  simpa only [Sides.avoid, monomialAt, Finset.compl_empty, Finset.subset_univ, ite_true,
    mul_one, moment, diff] using hh

noncomputable def tail (h : ℕ) :=
  ∑ A ∈ Finset.univ \ Internal.Shuffle.small M h, coeff F A * rate (U A)^t

theorem bound (h : ℕ) :
    |advantage g n p χ D - abs (tail g p E D base χ t h)| ≤
      (2:ℝ)^t * (LearningWithErrors.realAdvantage (binary d M χ) (run L t ∅) +
        LearningWithErrors.realAdvantage (binary n M χ) (run R t ∅)) +
        ∑ A ∈ Internal.Shuffle.small M h, |coeff F A| := by
  rw [BodyGrid.full g p D base χ]
  refine (abs_abs_sub_abs_le _ _).trans ((abs_sub_le _ (moment g p E D base χ t) _).trans
    (add_le_add ?_ ?_))
  · rw [abs_sub_comm, ← identity g p E D base χ t, abs_mul, abs_of_nonneg (by positivity :
      (0:ℝ) ≤ 2^t), advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
  rw [moment, tail, ← Finset.sum_sdiff (Finset.subset_univ (Internal.Shuffle.small M h)),
    add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (by unfold rate; positivity : 0 ≤ rate (U A))]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by unfold rate; positivity)
    (rate_le _))

end FormalProof4FHE.LWE.GSWOneCircular.BodyGrid.Power
