import FormalProof4FHE.LWE.GSWOneCircularWalshProductGraph

/-! # Removing low-order characters from the projection comparison -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

section

variable {G : Type} [AddCommGroup G] [Fintype G] {n r h w b u : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Rows" => Fin n → G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ

open NativeBias (correlated independentMean)
open NativeCube (Representative)

theorem norm_mean {I : Type} [Fintype I] (f : I → ℂ) :
    ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem recover (g : G → ℝ) (x : G) :
    (𝔼 z, ∑ χ : Dual, χ (x - z) * (g z:ℂ)) = g x := by
  simp only [← Finset.sum_mul,AddChar.sum_apply_eq_ite,sub_eq_zero,Fintype.expect_eq_sum_div_card,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

noncomputable def multiplier (D : G → G) (χ : Dual) :=
  (𝔼 y, χ (D y)) - 𝔼 y, χ y

theorem vanishes (D : G → G) (hd : Representative h D) (χ : Dual)
    (he : (2^h : ℕ) • χ = 0) : multiplier D χ = 0 := by
  rw [multiplier,sub_eq_zero]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  obtain ⟨y,hy⟩ := hd x
  conv_rhs => rw [hy]
  rw [χ.map_add_eq_mul,χ.map_nsmul_eq_pow,← χ.nsmul_apply,he]
  simp

theorem multiplier_le (D : G → G) (χ : Dual) : ‖multiplier D χ‖ ≤ 1 := by
  by_cases ht : χ = 0
  · simp [ht,multiplier]
  rw [multiplier,AddChar.expect_eq_zero_iff_ne_zero.mpr ht,sub_zero]
  simpa only [χ.norm_apply,Finset.expect_const Finset.univ_nonempty] using
    norm_mean (fun y ↦ χ (D y))

theorem convolve (D : G → G) (g : G → ℝ) (x : G) :
    (↑((𝔼 y, g (x + D y)) - 𝔼 y, g y) : ℂ) =
      𝔼 z, ∑ χ : Dual, multiplier D χ * χ (-z) * ((g z:ℂ) * χ x) := by
  have h (u : G → G) :
      (↑(𝔼 y, g (x + u y)) : ℂ) =
        𝔼 z, ∑ χ : Dual, (𝔼 y, χ (u y)) * χ (-z) * ((g z:ℂ) * χ x) := by
    rw [Complex.ofReal_expect]
    conv_lhs =>
      enter [2,y]
      rw [← recover g (x + u y)]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun z _ ↦ ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    simp only [Finset.expect_mul,sub_eq_add_neg,χ.map_add_eq_mul]
    exact Finset.expect_congr rfl fun _ _ ↦ by ring
  have hx : (𝔼 y, g (x + y)) = 𝔼 y, g y :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ ↦ rfl)
  rw [Complex.ofReal_sub,h D,← hx,h (fun y ↦ y),← Finset.expect_sub_distrib]
  simp only [multiplier,sub_mul,Finset.sum_sub_distrib]

theorem expand (D : G → G) (J : Test) :
    (↑((𝔼 s, correlated D J s) - 𝔼 s, independentMean J s) : ℂ) =
      𝔼 T, 𝔼 z, ∑ χ : Dual, multiplier D χ * χ (-z) * signal χ T (J T z) := by
  unfold correlated independentMean
  conv_lhs =>
    arg 1
    lhs
    rw [Finset.expect_comm]
  conv_lhs =>
    arg 1
    rhs
    rw [Finset.expect_comm]
  rw [← Finset.expect_sub_distrib,Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  rw [← Finset.expect_sub_distrib,Complex.ofReal_expect]
  have hx (s : K) := convolve D (fun z ↦ J T z s) (binarySubsetSum T s)
  simp_rw [hx]
  rw [Finset.expect_comm]
  simp only [Finset.expect_sum_comm,signal,Finset.mul_expect]

/-- Only the characters of order greater than the offset range
can contribute. The test still sees the whole table and the reported sum. -/
theorem comparison (D : G → G) (hd : Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    {ε : ℝ} (hp : 0 ≤ ε)
    (hs : ∀ χ : Dual, 2^h < addOrderOf χ →
      (𝔼 T, 𝔼 z, ‖signal χ T (J T z)‖) ≤ ε) :
    |(𝔼 s, correlated D J s) - 𝔼 s, independentMean J s| ≤ Fintype.card G * ε := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,expand]
  refine (norm_mean _).trans ((Finset.expect_le_expect
    (fun _ _ ↦ (norm_mean _).trans (Finset.expect_le_expect
      (fun _ _ ↦ norm_sum_le _ _)))).trans ?_)
  simp only [Finset.expect_sum_comm,norm_mul,AddChar.norm_apply,mul_one,← Finset.mul_expect]
  rw [← AddChar.card_eq (α := G)]
  rw [← Finset.card_univ,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun χ _ ↦ ?_)
  by_cases he : (2^h : ℕ) • χ = 0
  · simpa only [vanishes D hd χ he,norm_zero,zero_mul] using hp
  exact (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ norm_nonneg _) (multiplier_le D χ)).trans
      (hs χ (high_order hg he))

/-- A finite statistical bound, with the omitted coordinates chosen
separately for every pair of a table and a reported sum. -/
theorem omitted (D : G → G) (hd : Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    (ht : (16*b)^2 ≤ 2^h) (hb : 0 < b) (hn : n ≤ b*r) (hr : u*2^(h+1) ≤ r)
    (hf : ∀ T z s, |J T z s| ≤ 1) (hi : ∀ T z, Omits r (J T z)) :
    |(𝔼 s, correlated D J s) - 𝔼 s, independentMean J s| ≤ Fintype.card G * (1/2:ℝ)^u := by
  refine comparison D hd hg _ (by positivity) ?_
  intro χ ho
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty (fun z _ ↦ signal_mean χ ho ht hb hn hr
    (fun T ↦ J T z) (fun T ↦ hf T z) (fun T ↦ hi T z))

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct
