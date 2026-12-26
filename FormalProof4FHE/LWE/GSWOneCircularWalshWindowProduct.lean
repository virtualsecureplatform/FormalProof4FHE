import FormalProof4FHE.LWE.GSWOneCircularWalshWindowState

/-! # A multiplicative estimate for an arbitrary block computation -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshWindow

open Prediction
open WalshProduct

open Finset

open WalshMachine (series series_bound pair_mean)

/-! ## A sum of individual charges for the powers of a product -/

section

variable {m n w : ℕ} {S : Type} [Fintype S]
local notation "K" => Bits m
local notation "Phases" => Fin m → ℂ

theorem amgm (hm : 0 < m) (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∏ i, g i) ≤ (∑ i, g i^m) / m := by
  have h := Real.geom_mean_le_arith_mean univ (fun _ ↦ 1)
    (fun i ↦ g i^m) (by simp) (by simp; positivity) (fun i _ ↦ pow_nonneg (hg i) _)
  simp only [Real.rpow_one,Finset.prod_pow,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,one_mul] at h
  rwa [Real.pow_rpow_inv_natCast (prod_nonneg (s := univ) (f := g) fun i _ ↦ hg i) hm.ne'] at h

def phase (z : Phases) (s : K) := ∏ i, if s i then z i else 1

theorem phase_unit (z : Phases) (hz : ∀ i, ‖z i‖ = 1) (s : K) : ‖phase z s‖ = 1 := by
  rw [phase,norm_prod]
  exact prod_eq_one fun i _ ↦ by cases s i <;> simp [hz]

theorem phase_power (z : Phases) (j : ℕ) :
    (𝔼 s, phase z s ^ j) = ∏ i, (1 + z i ^ j)/2 := by
  unfold phase
  simp_rw [← Finset.prod_pow]
  rw [product_mean (fun i (b : Bool) ↦ (if b then z i else 1)^j)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp [add_comm]

noncomputable def mark (w m : ℕ) (z : ℂ) :=
  ∑ j ∈ range (period w), ‖(1+z^(j+1))/2‖^m

theorem mark_nonneg (w m : ℕ) (z : ℂ) : 0 ≤ mark w m z :=
  sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _

theorem charge (hm : 0 < m) (w : ℕ) (z : Phases) :
    moments (period w) (phase z) ≤ (∑ i, mark w m (z i))/m := by
  simp only [moments,phase_power,norm_prod,mark]
  rw [Finset.sum_comm (s := univ),Finset.sum_div]
  exact sum_le_sum fun _ _ ↦ amgm hm _ fun _ ↦ norm_nonneg _

end

/-! ## A multiplicative bound for a block with arbitrary compression -/

section

variable {m n w : ℕ} {S : Type} [Fintype S]
local notation "K" => Bits m
local notation "Phases" => Fin m → ℂ

theorem product_dominate (I : Finset (Fin m)) (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i) :
    1 + ∑ i ∈ I, g i ≤ ∏ i ∈ I, (1+g i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have hs : 0 ≤ ∑ j ∈ I, g j := sum_nonneg fun _ _ ↦ hg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hg i)))
    linarith only [mul_nonneg (hg i) hs]

noncomputable def factor (w m : ℕ) (z : ℂ) :=
  1 + (2*saving w/m) * mark w m z

theorem factor_one (hw : 0 < w) (m : ℕ) (z : ℂ) : 1 ≤ factor w m z := by
  have := saving_pos hw
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mark_nonneg _ _ _))

theorem factor_nonneg (hw : 0 < w) (m : ℕ) (z : ℂ) : 0 ≤ factor w m z :=
  zero_le_one.trans (factor_one hw m z)

theorem product_bound (hw : 0 < w) (hm : 0 < m) (z : Phases) :
    1-saving w + saving w * moments (period w) (phase z) ≤
      (1-saving w) * ∏ i, factor w m (z i) := by
  have hp := saving_pos hw
  have hh := saving_le hw
  have ha : 0 ≤ ∑ i, mark w m (z i) := sum_nonneg fun _ _ ↦ mark_nonneg _ _ _
  have h := product_dominate univ (fun i ↦ 2*saving w/m * mark w m (z i))
    (fun i ↦ mul_nonneg (by positivity) (mark_nonneg _ _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-saving w))
  rw [← Finset.mul_sum]
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (charge hm w z) hp.le)) ?_
  have he : 0 ≤ (1-2*saving w) * (saving w * ((∑ i, mark w m (z i))/m)) :=
    mul_nonneg (by linarith) (by positivity)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [he]

theorem block (hw : 0 < w) (hm : 0 < m) (z : Phases) (hz : ∀ i, ‖z i‖ = 1)
    (σ : K → S) (hs : Fintype.card S ≤ w) {B : ℝ} (hb : 0 ≤ B)
    (v : S → ℂ) (hv : ∀ i, ‖v i‖ ≤ B) :
    ‖𝔼 s, phase z s * v (σ s)‖ ≤ ((1-saving w) * ∏ i, factor w m (z i))*B :=
  (scaled hw _ (phase_unit z hz) σ hs hb v hv).trans
    (mul_le_mul_of_nonneg_right (product_bound hw hm z) hb)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshWindow
