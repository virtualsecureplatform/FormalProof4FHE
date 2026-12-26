import FormalProof4FHE.LWE.GSWOneCircularWalshMachineStates

/-! # Estimating a random phase from the state information -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshWindow

open Prediction
open WalshProduct

open Finset

open WalshMachine (series series_bound pair_mean)

/-! ## Representing a state by a phase on the unit circle -/

section

variable {X S : Type} [Fintype X] [Nonempty X] [Fintype S] {w t l : ℕ}

noncomputable def direction (c : ℂ) : ℂ := if c = 0 then 1 else c / (‖c‖:ℂ)

theorem unit (c : ℂ) : ‖direction c‖ = 1 := by
  by_cases he : c = 0
  · simp [direction,he]
  rw [direction,ite_eq_right he,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr he)]

theorem rescale (c : ℂ) : (‖c‖:ℂ) * direction c = c := by
  by_cases he : c = 0
  · simp [he]
  rw [direction,ite_eq_right he,mul_div_cancel₀]
  exact_mod_cast (norm_ne_zero_iff.mpr he)

theorem distance (c : ℂ) : ‖direction c - c‖ = |1-‖c‖| := by
  have hh : direction c - c = ((1-‖c‖:ℝ):ℂ) * direction c := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,rescale]
  rw [hh,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem nearest {z : ℂ} (hz : ‖z‖ = 1) (c : ℂ) : ‖z-direction c‖ ≤ 2*‖z-c‖ := by
  have he := abs_norm_sub_norm_le z c
  rw [hz,← distance,norm_sub_rev (direction c)] at he
  exact (norm_sub_le_norm_sub_add_norm_sub z c _).trans (by linarith)

end

/-! ## Mean squared error of approximating a phase using a state -/

section

variable {X S : Type} [Fintype X] [Nonempty X] [Fintype S] {w t l : ℕ}

theorem one_distance (z c v : ℂ) (hz : ‖z‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖z - direction (c * conj v)‖^2 ≤
      4 * ((1 + ‖c‖^2) - 2*((z*v) * conj c).re) := by
  have he : ‖c * conj v‖ ≤ ‖c‖ := by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) hv
  refine (pow_le_pow_left₀ (norm_nonneg _) (nearest hz (c*conj v)) 2).trans ?_
  rw [mul_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hz,
    show z * conj (c * conj v) = z*v*conj c by simp; ring]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2]

theorem distance_mean (z v : X → ℂ) (hz : ∀ x, ‖z x‖ = 1) (hv : ∀ x, ‖v x‖ ≤ 1) :
    let c := 𝔼 x, z x * v x
    (𝔼 x, ‖z x - direction (c * conj (v x))‖^2) ≤ 4 * (1-‖c‖^2) := by
  intro c
  refine (Finset.expect_le_expect fun x _ ↦ one_distance (z x) c (v x) (hz x) (hv x)).trans_eq ?_
  have he : (𝔼 x, (z x * v x * conj c).re) = ‖c‖^2 := by
    rw [← Complex.re_expect,← Finset.expect_mul]
    change (c * conj c).re = _
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [← Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_const univ_nonempty,
    ← Finset.mul_expect,he]
  ring

end

/-! ## Short geometric sums from low powers of a random phase -/

section

variable {X S : Type} [Fintype X] [Nonempty X] [Fintype S] {w t l : ℕ}

noncomputable def moments (l : ℕ) (z : X → ℂ) :=
  ∑ j ∈ range l, ‖𝔼 x, z x^(j+1)‖

theorem series_next {z : ℂ} (hz : ‖z‖ = 1) (t : ℕ) :
    ‖series (t+1) z‖^2 = ‖series t z‖^2 + 1 +
      2 * (∑ j ∈ range t, z^(j+1)).re := by
  have he : series (t+1) z = z*series t z + 1 := by
    simp only [series,sum_range_succ',Finset.mul_sum,pow_succ',pow_zero]
  have hs : ∑ j ∈ range t, z^(j+1) = z*series t z := by simp [series,mul_sum,pow_succ']
  rw [he,hs,← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
    norm_mul,hz,one_mul]
  simp

theorem series_average (z : X → ℂ) (hz : ∀ x, ‖z x‖ = 1) (ht : t ≤ l) :
    (𝔼 x, ‖series t (z x)‖^2) ≤ t * (1+2*moments l z) := by
  induction t with
  | zero => simp [series]
  | succ t ih =>
    simp only [series_next (hz _),Finset.expect_add_distrib,Finset.expect_const univ_nonempty,
      ← Finset.mul_expect,← Complex.re_expect,Finset.expect_sum_comm]
    have he : (∑ j ∈ range t, 𝔼 x, z x^(j+1)).re ≤ moments l z := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ ↦ norm_nonneg _)
    rw [Nat.cast_succ]
    linarith only [ih (by omega),he]

omit [Nonempty X] in
theorem shifted_moments (z : X → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    moments l (fun x ↦ z x * conj c) = moments l z := by
  simp only [moments,mul_pow,← Finset.expect_mul,norm_mul,norm_pow,Complex.norm_conj,hc,
    one_pow,mul_one]

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshWindow
