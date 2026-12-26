import FormalProof4FHE.LWE.GSWOneCircularWordRectangleProtocol
import FormalProof4FHE.LWE.GSWOneCircularNativeWordFamily

/-! # Two small offsets and the total character mass -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WordDither

open Finset
open WalshProduct (norm_mean high_order recover)
open WordRectangle (response Form)
open NativeCube (Representative)

/-! ## Counting character mass for a difference of two offsets -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {h : ℕ}
local notation "Dual" => AddChar G ℂ

noncomputable def energy (D : G → G) (χ : Dual) := ‖𝔼 y, χ (D y)‖^2

noncomputable def coeff (D : G → G) (χ : Dual) :=
  (𝔼 x, 𝔼 y, χ (D x - D y)) - 𝔼 x, χ x

theorem square (D : G → G) (χ : Dual) :
    (𝔼 x, 𝔼 y, χ (D x - D y)) = (energy D χ:ℂ) := by
  have he : (𝔼 y, conj (χ (D y))) = conj (𝔼 y, χ (D y)) := by
    simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  simp only [sub_eq_add_neg,χ.map_add_eq_mul,χ.map_neg_eq_conj,← Finset.mul_expect,
    ← Finset.expect_mul,he,Complex.mul_conj,Complex.normSq_eq_norm_sq,energy]

theorem coeff_le (D : G → G) (χ : Dual) : ‖coeff D χ‖ ≤ energy D χ := by
  by_cases he : χ = 0
  · simp [he,coeff,energy]
  rw [coeff,square,AddChar.expect_eq_zero_iff_ne_zero.mpr he,sub_zero,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem vanish (D : G → G) (hd : Representative h D) (χ : Dual)
    (he : (2^h : ℕ) • χ = 0) : coeff D χ = 0 := by
  by_cases hn : χ = 0
  · simp [coeff,hn]
  have h0 := WalshProduct.vanishes D hd χ he
  rw [WalshProduct.multiplier,AddChar.expect_eq_zero_iff_ne_zero.mpr hn,sub_zero] at h0
  rw [coeff,square,energy,h0,AddChar.expect_eq_zero_iff_ne_zero.mpr hn]
  simp

noncomputable def collisions (D : G → G) (x : G) :=
  #{y | D x = D y}

theorem mass (D : G → G) :
    (∑ χ : Dual, energy D χ) = 𝔼 x, (collisions D x:ℝ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← square,← Finset.expect_sum_comm,Complex.ofReal_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp only [AddChar.sum_apply_eq_ite,sub_eq_zero,Fintype.expect_eq_sum_div_card]
  have he (y) : (if D x = D y then (Fintype.card G:ℂ) else 0) =
      (if D x = D y then (1:ℂ) else 0) * Fintype.card G := by split <;> simp
  simp_rw [he]
  rw [← sum_mul,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    sum_boole]
  simp only [collisions,Complex.ofReal_natCast]

end

/-! ## The response comparison with the two offsets -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {n a b h : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Row" => G → ℝ
local notation "Mask" => Fin n → G
local notation "Test" => G → (Fin n → G) → ℝ

theorem convolution (D : G → G) (g : Row) (x : G) :
    (↑((𝔼 a, 𝔼 b, g (x + (D a - D b))) - 𝔼 z, g z) : ℂ) =
      𝔼 z, ∑ χ : Dual, coeff D χ * χ (-z) * ((g z:ℂ) * χ x) := by
  have h (v : G → G → G) : (↑(𝔼 a, 𝔼 b, g (x + v a b)) : ℂ) =
      𝔼 z, ∑ χ : Dual, (𝔼 a, 𝔼 b, χ (v a b)) * χ (-z) * ((g z:ℂ) * χ x) := by
    simp only [Complex.ofReal_expect]
    conv_lhs =>
      enter [2,a,2,b]
      rw [← recover g (x + v a b)]
    conv_lhs =>
      enter [2,a]
      rw [Finset.expect_comm]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun z _ ↦ ?_
    simp only [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    simp only [Finset.expect_mul,sub_eq_add_neg,χ.map_add_eq_mul]
    refine Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ ?_
    ring
  have hx : (𝔼 a, 𝔼 _ : G, g (x + a)) = 𝔼 z, g z := by
    simp only [expect_const univ_nonempty]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ ↦ rfl)
  rw [Complex.ofReal_sub,h (fun a b ↦ D a - D b),← hx,h (fun a _ ↦ a),← expect_sub_distrib]
  simp only [coeff,expect_const univ_nonempty,sub_mul,Finset.sum_sub_distrib]

noncomputable def gap (D : G → G) (J : Test) :=
  𝔼 x : Mask, ((𝔼 a, 𝔼 b, J ((∑ i, x i) + (D a - D b)) x) - 𝔼 z, J z x)

theorem expand (D : G → G) (J : Test) :
    (gap D J:ℂ) = 𝔼 z, ∑ χ : Dual, coeff D χ * χ (-z) * response χ (J z) := by
  rw [gap,Complex.ofReal_expect]
  have h (x : Mask) := convolution D (fun z ↦ J z x) (∑ i, x i)
  simp_rw [h]
  rw [Finset.expect_comm]
  simp only [Finset.expect_sum_comm,response,Finset.mul_expect]

end

/-! ## The number of high digits determines the cost of the character sum -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {n h w : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Test" => G → (Fin n → G) → ℝ

theorem comparison (D : G → G) (J : Test) (hd : Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) {B ε : ℝ} (he : 0 ≤ ε)
    (hc : ∀ x, (collisions D x:ℝ) ≤ B)
    (hs : ∀ χ : Dual, 2^h < addOrderOf χ → ∀ z, ‖response χ (J z)‖ ≤ ε) :
    |gap D J| ≤ B * ε := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,expand]
  refine (norm_mean _).trans (Finset.expect_le univ_nonempty fun z _ ↦ ?_)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ χ : Dual, energy D χ * ε := by
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      rw [norm_mul,norm_mul,χ.norm_apply,mul_one]
      by_cases hn : (2^h : ℕ) • χ = 0
      · rw [vanish D hd χ hn,norm_zero,zero_mul]
        exact mul_nonneg (sq_nonneg _) he
      exact mul_le_mul (coeff_le D χ) (hs χ (high_order hg hn) z) (norm_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,mass]
      exact mul_le_mul_of_nonneg_right (Finset.expect_le univ_nonempty fun _ _ ↦ hc _) he

end

section

variable {n q h w a b l r k : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "Test" => ZMod q → (Fin n → ZMod q) → ℝ
local notation "Half" => (1/2:ℝ)^k
open NativeWord (bottom bottom_rep)

theorem count (hq : q = 2^w) (hh : h ≤ w) (x : Q) :
    collisions (bottom h) x ≤ 2^(w-h) := by
  have hm : 2^h ≤ q := by rw [hq]; exact Nat.pow_le_pow_right (by decide) hh
  have hv (y : Q) : (bottom h y).val = y.val % 2^h := by
    rw [bottom,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le hm)]
  rw [collisions,← Finset.card_range (2^(w-h))]
  apply Finset.card_le_card_of_injOn (fun y : Q ↦ y.val / 2^h)
  · intro y _
    rw [Finset.mem_coe,mem_range,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
      Nat.sub_add_cancel hh,← hq]
    exact y.val_lt
  intro y hy z hz he
  simp only [Finset.mem_coe,Finset.mem_filter] at hy hz
  have hd := hy.2.symm.trans hz.2
  have hmod := congrArg ZMod.val hd
  rw [hv,hv] at hmod
  change y.val / 2^h = z.val / 2^h at he
  apply ZMod.val_injective
  exact (Nat.mod_add_div y.val (2^h)).symm.trans
    (by rw [hmod,he,Nat.mod_add_div])

theorem finite (hq : q = 2^w) (hh : h ≤ w) (hl : 4*2^a ≤ l) (ho : l ≤ 2^h)
    (hn : r + 8*l^2*(w-h+k+1) ≤ n) (hb : b+(w-h+k+1) ≤ a*r)
    (J : Test) (hj : ∀ z, Form (2^b) (J z)) :
    |gap (bottom h) J| ≤ Half := by
  have hg (x : Q) : (2^w : ℕ) • x = 0 := by
    rw [← hq,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  refine (comparison _ J (bottom_rep h) hg (B := (2:ℝ)^(w-h))
    (ε := 2 * (1/2:ℝ)^(w-h+k+1)) (by positivity)
    (fun x ↦ by exact_mod_cast count hq hh x)
    (fun χ hc z ↦ WordRectangle.decay χ (ho.trans_lt hc) hl hn hb (hj z))).trans_eq ?_
  rw [pow_succ,pow_add]
  calc
    _ = (2^(w-h)*(1/2:ℝ)^(w-h)) * (1/2:ℝ)^k := by ring
    _ = _ := by rw [← mul_pow]; norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.WordDither
