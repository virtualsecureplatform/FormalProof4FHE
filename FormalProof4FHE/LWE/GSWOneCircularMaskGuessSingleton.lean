import FormalProof4FHE.LWE.GSWOneCircularMaskGuessOrder

/-! # Exact signed cancellations forced by the missing diagonal products -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique GSWQuadraticPreimageGSW

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
  (s : Bits n) (i : Fin d)
local notation "c" => term g p χ D e s

theorem singleton :
    shifted g p e s {i} = Direct.signal g p s ∅ := by
  let v : Fin n → ZMod q := perturb e s {i}
  have hv (j : Fin n) (h : j ≠ e (.inl i)) : v j = 0 := by
    obtain ⟨x,rfl⟩ := e.surjective j
    cases x <;> simp [v, perturb, join, offset] at h ⊢
    simp [h]
  have hz : Layout.cross g n p v = 0 := by
    funext j
    refine Fin.addCases (m := p) (n := columns g n) (fun _ ↦ ?_) (fun u ↦ ?_) j
    · rw [Layout.cross, Fin.addCases_left]; rfl
    simp only [Layout.cross, Fin.addCases_right, dotProduct, mulVec]
    change _ = (0 : ZMod q)
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = e (.inl i)
    · rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y = e (.inl i)
      · rw [hx, hy]
        unfold quadratic
        split <;> simp
        intro h ha hb
        exact (h (hb.symm.trans ha)).elim
      simp [hv y hy]
    simp [hv x hx]
  exact sub_eq_self.mpr hz

theorem character (a w : Bits d) :
    (Parity.walsh w (guessAt a {i}) : ℝ) =
      (if w i then -(Parity.walsh w a : ℝ) else (Parity.walsh w a : ℝ)) := by
  unfold Parity.walsh
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, Parity.bitSign (w j && guessAt a {i} j)) =
      ∏ j ∈ Finset.univ.erase i, Parity.bitSign (w j && a j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [guessAt, Parity.flipBy, Parity.combine, (Finset.mem_erase.mp hj).1]
  rw [h, ← Finset.mul_prod_erase _ (fun j ↦ Parity.bitSign (w j && a j))
    (Finset.mem_univ i)]
  cases hw : w i <;> cases ha : a i <;>
    simp [guessAt, Parity.flipBy, Parity.combine, ha, Parity.bitSign]

theorem cancel :
    (∑ w, if w i then c w else 0) = 0 := by
  let a := ((join e Bool).symm s).1
  let b := guessAt a {i}
  have h : (∑ w, (Parity.walsh w b : ℝ) *
      𝔼 u, (Parity.walsh w u : ℝ) * Menu.bias g p χ D (model g p e u) s) = ∑ w, c w := by
    rw [invert]
    simp only [Finset.mul_expect, ← mul_assoc, ← Finset.expect_sum_comm, ← Finset.sum_mul,
      SearchFiber.orthogonal]
    rw [Fintype.expect_eq_sum_div_card]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_div_cancel_left₀ _ (by positivity), Menu.bias, show b = guessAt a {i} from rfl]
    unfold a
    rw [match_phase, singleton]
  have he : (∑ w, (c w - 2 * (if w i then c w else 0))) = ∑ w, c w := by
    refine Eq.trans (Finset.sum_congr rfl fun w _ ↦ ?_) h
    rw [show b = guessAt a {i} from rfl, character]
    unfold term a
    cases w i <;> simp
    ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  linarith

noncomputable def factor (v : Fin d → ℝ) (w : Bits d) :=
  1 - ∑ j, if w j then v j else 0

theorem preserve (v : Fin d → ℝ) :
    (∑ w, factor v w * c w) = ∑ w, c w := by
  simp only [factor, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  suffices h : ∀ j : Fin d, (∑ w, (if w j then v j else 0) * c w) = 0 by
    rw [Finset.sum_eq_zero (fun j _ ↦ h j), sub_zero]
  intro j
  simp only [ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum, cancel, mul_zero]

theorem degree_factor (b : ℝ) (w : Bits d) :
    factor (fun _ ↦ b) w = 1 - ((supportAt w).card : ℝ) * b := by
  have h : supportAt w = Finset.univ.filter (fun j ↦ w j = true) := by
    ext j
    simp [supportAt, guessAt, Parity.flipBy, Parity.combine, Parity.emptyBits]
  rw [factor, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h]

theorem omit_degree (j : ℕ) (hj : 0 < j) (w : Bits d) (hw : (supportAt w).card = j) :
    factor (fun _ ↦ (j:ℝ)⁻¹) w = 0 := by
  rw [degree_factor, hw, mul_inv_cancel₀ (by positivity), sub_self]

theorem center (w : Bits d) :
    |factor (fun _ ↦ 2 / (d:ℝ)) w| ≤ 1 := by
  rw [degree_factor]
  by_cases h : d = 0
  · simp [h]
  have hc : (supportAt w).card ≤ d := by simpa using Finset.card_le_univ (supportAt w)
  have he : ((supportAt w).card : ℝ) * (2 / (d:ℝ)) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num)
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ ((supportAt w).card : ℝ) * (2 / (d:ℝ)) by positivity]

variable (v : Bits n → Fin d → ℝ)
local notation "t" => size g p χ D e

noncomputable def weighted :=
  𝔼 a, ∑ w, factor (v a) w * retained g p χ D e (fun _ ↦ low d t) a w

theorem weighted_bound (L : ℝ) (hl : 0 ≤ L) (hv : ∀ a w, |factor (v a) w| ≤ L) :
    |Direct.curve g p χ D ∅ - weighted g p χ D e v| ≤ L * (3 * t) := by
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have h := absolute_bound g p χ D e (fun _ ↦ low d t)
  rw [Finset.expect_const Finset.univ_nonempty, pow_succ, ← mul_assoc _ (_^2)] at h
  have hh := mul_le_mul_of_nonneg_right (low_size d t) ht
  have he : 2 * t + ((low d t).card : ℝ) * t^2 * t ≤ 3 * t := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans he) hl)
  rw [origin g p χ D e, weighted, ← Finset.expect_sub_distrib, Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun a _ ↦ ?_)
  rw [← preserve g p χ D e a (v a), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hv a w) (abs_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
