import FormalProof4FHE.LWE.GSWOneCircularMaskGuessSingletonFamily

/-! # A second Walsh cancellation with an explicit two-coordinate correction -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
  (s : Bits n) (i j : Fin d)
local notation "c" => term g p χ D e s

noncomputable def correction :=
  Menu.value g p χ D s (shifted g p e s {i,j}) -
    Menu.value g p χ D s (Direct.signal g p s ∅)

theorem flip_twice (a : Bits d) (h : i ≠ j) :
    guessAt (guessAt a {i}) {j} = guessAt a {i,j} := by
  funext u
  by_cases hi : u = i
  · subst u
    simp [guessAt, Parity.flipBy, Parity.combine, h]
  simp [guessAt, Parity.flipBy, Parity.combine, hi]

theorem joint :
    4 * (∑ w, if w i && w j then c w else 0) = correction g p χ D e s i j := by
  by_cases hij : i = j
  · subst j
    simp only [Bool.and_self, cancel, correction, Finset.insert_eq_of_mem
      (Finset.mem_singleton_self _), singleton, sub_self, mul_zero]
  let a := ((join e Bool).symm s).1
  let b := guessAt a {i,j}
  have h : (∑ w, (Parity.walsh w b : ℝ) *
      𝔼 u, (Parity.walsh w u : ℝ) * Menu.bias g p χ D (model g p e u) s) =
      (∑ w, c w) + correction g p χ D e s i j := by
    rw [invert]
    simp only [Finset.mul_expect, ← mul_assoc, ← Finset.expect_sum_comm, ← Finset.sum_mul,
      SearchFiber.orthogonal]
    rw [Fintype.expect_eq_sum_div_card]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_div_cancel_left₀ _ (by positivity), Menu.bias]
    unfold b a
    rw [match_phase, correction]
    ring
  have he : (∑ w, (c w - 2 * (if w i then c w else 0) -
      2 * (if w j then c w else 0) + 4 * (if w i && w j then c w else 0))) =
      (∑ w, c w) + correction g p χ D e s i j := by
    refine Eq.trans (Finset.sum_congr rfl fun w _ ↦ ?_) h
    unfold b
    rw [← flip_twice i j a hij, character, character]
    unfold term a
    cases w i <;> cases w j <;> simp <;> ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    cancel, mul_zero, sub_zero] at he
  exact add_left_cancel he

theorem product (u v : Fin d → ℝ) :
    (∑ w, factor u w * factor v w * c w) =
      (∑ w, c w) + ∑ x, ∑ y, u x * v y * (correction g p χ D e s x y / 4) := by
  have he (w : Bits d) : factor u w * factor v w * c w =
      factor u w * c w + factor v w * c w - c w +
      ∑ x, ∑ y, u x * v y * (if w x && w y then c w else 0) := by
    have hh (x y : Fin d) :
        u x * v y * (if w x && w y then c w else 0) =
        (if w x then u x else 0) * (if w y then v y else 0) * c w := by
      cases w x <;> cases w y <;> simp
    simp only [hh, ← Finset.sum_mul, ← Finset.mul_sum, factor]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    preserve, preserve, add_sub_cancel_right, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum, ← joint]
  ring

variable (u v : Bits n → Fin d → ℝ)
local notation "t" => size g p χ D e

noncomputable def second :=
  𝔼 a, ((∑ w, factor (u a) w * factor (v a) w *
    retained g p χ D e (fun _ ↦ low d t) a w) -
      ∑ x, ∑ y, u a x * v a y * (correction g p χ D e a x y / 4))

theorem second_bound (L : ℝ) (hl : 0 ≤ L)
    (hv : ∀ a w, |factor (u a) w * factor (v a) w| ≤ L) :
    |Direct.curve g p χ D ∅ - second g p χ D e u v| ≤ L * (3 * t) := by
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have h := absolute_bound g p χ D e (fun _ ↦ low d t)
  rw [Finset.expect_const Finset.univ_nonempty, pow_succ, ← mul_assoc _ (_^2)] at h
  have hh := mul_le_mul_of_nonneg_right (low_size d t) ht
  have he : 2 * t + ((low d t).card : ℝ) * t^2 * t ≤ 3 * t := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans he) hl)
  rw [origin g p χ D e, second, ← Finset.expect_sub_distrib, Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun a _ ↦ ?_)
  rw [sub_sub_eq_add_sub, ← product, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hv a w) (abs_nonneg _)

theorem square_identity :
    second g p χ D e (fun _ _ ↦ 2 / (d:ℝ)) (fun _ _ ↦ 2 / (d:ℝ)) =
      𝔼 a, ((∑ w, (1 - 2 * ((supportAt w).card : ℝ) / d)^2 *
        retained g p χ D e (fun _ ↦ low d t) a w) -
        𝔼 x, 𝔼 y, correction g p χ D e a x y) := by
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  apply congrArg₂ (· - ·)
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [degree_factor]
    ring
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← Finset.sum_div, ← Finset.mul_sum]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
