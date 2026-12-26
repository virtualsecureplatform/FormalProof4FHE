import FormalProof4FHE.LWE.GSWOneCircularWalshWindowPhases

/-! # Correlation after compression to a finite set of states -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshWindow

open Prediction
open WalshProduct

open Finset

open WalshMachine (series series_bound pair_mean)

/-! ## Paying for an arbitrary selection among finitely many phases -/

section

variable {X S : Type} [Fintype X] [Nonempty X] [Fintype S] {w t l : ℕ}

theorem state_average (l : ℕ) (z : X → ℂ) (hz : ∀ x, ‖z x‖ = 1) (σ : X → S)
    (d : S → ℂ) (hd : ∀ i, ‖d i‖ = 1) (hw : Fintype.card S ≤ w) :
    (𝔼 x, ‖series l (z x * conj (d (σ x)))‖^2) ≤ w * (l * (1+2*moments l z)) := by
  let g (i : S) (x : X) := ‖series l (z x * conj (d i))‖^2
  calc
    _ ≤ 𝔼 x, ∑ i, g i x := Finset.expect_le_expect fun x _ ↦
      single_le_sum (f := fun i ↦ g i x) (fun _ _ ↦ sq_nonneg _) (mem_univ (σ x))
    _ = ∑ i, 𝔼 x, g i x := by rw [Finset.expect_sum_comm]
    _ ≤ ∑ _ : S, l * (1+2*moments l z) := by
      refine sum_le_sum fun i _ ↦ ?_
      have he := series_average (fun x ↦ z x * conj (d i))
        (fun x ↦ by rw [norm_mul,Complex.norm_conj,hd,hz,one_mul]) (le_refl l)
      rwa [shifted_moments z (hd i)] at he
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      have hm : 0 ≤ moments l z := sum_nonneg fun _ _ ↦ norm_nonneg _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)

theorem shift_distance {z c : ℂ} (hc : ‖c‖ = 1) :
    ‖1-z*conj c‖ = ‖z-c‖ := by
  have hh : 1-z*conj c = (c-z)*conj c := by
    rw [sub_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    simp
  rw [hh,norm_mul,Complex.norm_conj,hc,mul_one,norm_sub_rev]

end

/-! ## A moment inequality for a phase passed through a finite set -/

section

variable {X S : Type} [Fintype X] [Nonempty X] [Fintype S] {w t l : ℕ}

theorem approximation (l : ℕ) (z : X → ℂ) (hz : ∀ x, ‖z x‖ = 1)
    (σ : X → S) (hw : Fintype.card S ≤ w) (v : S → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    (l:ℝ)^2 ≤ 2 * (w * (l * (1+2*moments l z))) +
      8 * (l:ℝ)^4 * (1-‖𝔼 x, z x * v (σ x)‖^2) := by
  let c := 𝔼 x, z x * v (σ x)
  let d (i : S) := direction (c * conj (v i))
  have hd (i : S) : ‖d i‖ = 1 := unit _
  let g (x : X) := ‖series l (z x * conj (d (σ x)))‖^2
  let e (x : X) := ‖z x - d (σ x)‖^2
  have h (x : X) : (l:ℝ)^2 ≤ 2*g x + 2*(l:ℝ)^4 * e x := by
    have hs := series_bound (z := z x * conj (d (σ x)))
      (by rw [norm_mul,Complex.norm_conj,hd,hz,one_mul]) l
    rwa [shift_distance (hd _)] at hs
  have ht : (l:ℝ)^2 ≤ 𝔼 x, (2*g x + 2*(l:ℝ)^4 * e x) :=
    Finset.le_expect univ_nonempty fun x _ ↦ h x
  rw [Finset.expect_add_distrib,← Finset.mul_expect,← Finset.mul_expect] at ht
  have he : (𝔼 x, e x) ≤ 4*(1-‖c‖^2) :=
    distance_mean z (v ∘ σ) hz (fun x ↦ hv _)
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_left
    (state_average l z hz σ d hd hw) (by norm_num)) ?_)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(l:ℝ)^4)).trans_eq (by unfold c; ring)

end

/-! ## A contraction estimate with arbitrary state transitions -/

section

variable {X S : Type} [Fintype X] [Nonempty X] [Fintype S] {w t l : ℕ}

def period (w : ℕ) := 8*w
def denominator (w : ℕ) := 32*(period w)^2
noncomputable def saving (w : ℕ) := 1/(denominator w:ℝ)

theorem positive (hw : 0 < w) : 0 < denominator w := by unfold denominator period; positivity

theorem saving_pos (hw : 0 < w) : 0 < saving w := by
  have := positive hw
  unfold saving
  positivity

theorem saving_le (hw : 0 < w) : saving w ≤ 1/2 := by
  have h : 2 ≤ denominator w := by
    have := Nat.pow_le_pow_left (show 1 ≤ period w by unfold period; omega) 2
    unfold denominator
    omega
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

theorem algebra (hw : 0 < w) (a x : ℝ)
    (h : (period w:ℝ)^2 ≤ 2 * (w * (period w * (1 + 2*a))) + 8 * (period w:ℝ)^4 * (1-x^2)) :
    x ≤ 1-saving w + saving w*a := by
  unfold saving denominator period at *
  push_cast at *
  have he : 1-a ≤ 16 * (8*(w:ℝ))^2 * (1-x^2) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 32*(w:ℝ)^2)
    nlinarith only [h,sq_nonneg (w:ℝ)]
  have hx : 1-x^2 ≤ 2*(1-x) := by linarith [sq_nonneg (x-1)]
  have hh := he.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  field_simp
  linarith only [hh]

/-- The output v can be the expected continuation after the next state is chosen. -/
theorem contraction (hw : 0 < w) (z : X → ℂ) (hz : ∀ x, ‖z x‖ = 1)
    (σ : X → S) (hs : Fintype.card S ≤ w) (v : S → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖𝔼 x, z x * v (σ x)‖ ≤ 1-saving w + saving w*moments (period w) z :=
  algebra hw _ _ (approximation _ z hz σ hs v hv)

theorem scaled (hw : 0 < w) (z : X → ℂ) (hz : ∀ x, ‖z x‖ = 1)
    (σ : X → S) (hs : Fintype.card S ≤ w) {B : ℝ} (hb : 0 ≤ B)
    (v : S → ℂ) (hv : ∀ i, ‖v i‖ ≤ B) :
    ‖𝔼 x, z x * v (σ x)‖ ≤ (1-saving w + saving w*moments (period w) z)*B := by
  rcases hb.eq_or_lt with h|h
  · subst B
    have he (i : S) : v i = 0 := norm_le_zero_iff.mp (hv i)
    simp [he]
  have hu (i : S) : ‖v i / (B:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_le_iff₀ h,one_mul]
    exact hv i
  have he := contraction hw z hz σ hs _ hu
  simp only [← mul_div_assoc,← Finset.expect_div,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h] at he
  exact (div_le_iff₀ h).mp he

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshWindow
