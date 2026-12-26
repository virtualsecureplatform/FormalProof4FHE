import FormalProof4FHE.LWE.GSWOneCircularWalshWindowProduct

/-! # A damped kernel for the average cost of each bit -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshWindow

open Prediction
open WalshProduct

open Finset

open WalshMachine (series series_bound pair_mean)

/-! ## Decay away from a zero phase -/

section

variable {p t j w : ℕ}
variable {G : Type} [AddCommGroup G] [Fintype G]

theorem power_drop (t : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    t * x^t * (1-x) ≤ 1 := by
  have he : (t:ℝ) * x^t ≤ ∑ i ∈ range t, x^i := by
    simpa using (sum_le_sum (s := range t) (f := fun _ ↦ x^t) (g := fun i ↦ x^i)
      fun _ h ↦ pow_le_pow_of_le_one hx hu (mem_range.mp h).le)
  refine (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu)).trans ?_
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

theorem chord {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1-z‖^2 = 4*(1 - WalshProduct.coin z false) := by
  have he := coin_sum hz
  rw [Fintype.sum_bool] at he
  have h : WalshProduct.coin z true = ‖1-z‖^2/4 := by
    norm_num [WalshProduct.coin,sign,sub_eq_add_neg,norm_div]
    ring
  rw [h] at he
  linarith only [he]

theorem drop_bound (p : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (p:ℝ)^2 * WalshProduct.coin z false ^ (4*p^2) * ‖1-z‖^2 ≤ 1 := by
  have he : WalshProduct.coin z false ≤ 1 := by
    linarith only [chord hz,sq_nonneg ‖1-z‖]
  have hd := power_drop (4*p^2) (coin_nonneg _ _) he
  push_cast at hd
  rw [chord hz]
  linarith only [hd]

noncomputable def damp (p : ℕ) := 1 - 1/(p:ℝ)

theorem damp_mem (hp : 0 < p) : 0 ≤ damp p ∧ damp p ≤ 1 := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (by positivity)⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hp

end

/-! ## A damped geometric kernel bounding high powers -/

section

variable {p t j w : ℕ}
variable {G : Type} [AddCommGroup G] [Fintype G]

noncomputable def kernel (p : ℕ) (z : ℂ) := series p ((damp p : ℂ)*z)

theorem lower (hp : 0 < p) {z : ℂ} (hz : ‖z‖ = 1) :
    1/4 ≤ ‖kernel p z‖^2 * ‖1-(damp p : ℂ)*z‖^2 := by
  have hd : (damp p)^p ≤ 1/2 := by
    simpa [damp] using WalshMachine.decay hp (b := 1) (n := p) (by simp)
  have ht := norm_sub_norm_le (1:ℂ) (((damp p:ℂ)*z)^p)
  rw [norm_one,norm_pow,norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (damp_mem hp).1] at ht
  rw [← mul_pow,← norm_mul,kernel,series,geom_sum_mul_neg]
  exact (show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [hd,ht]) _)

theorem upper (hp : 0 < p) {z : ℂ} (hz : ‖z‖ = 1) :
    (p:ℝ)^2 * ‖1-(damp p : ℂ)*z‖^2 ≤ 2+2*(p:ℝ)^2*‖1-z‖^2 := by
  have he : ‖z - (damp p:ℂ)*z‖ = 1/(p:ℝ) := by
    rw [← one_sub_mul,norm_mul,hz,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,damp,sub_sub_cancel,abs_of_pos (by positivity)]
  have hu := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) z ((damp p:ℂ)*z)
  rw [he] at hu
  have h : (p:ℝ) * ‖1-(damp p:ℂ)*z‖ ≤ p * ‖1-z‖ + 1 := by
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p)).trans_eq ?_
    rw [mul_add,mul_one_div,div_self (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by positivity) h 2,sq_nonneg ((p:ℝ)*‖1-z‖ - 1)]

theorem kernel_bound (hp : 0 < p) {z : ℂ} (hz : ‖z‖ = 1) :
    (p:ℝ)^2 * WalshProduct.coin z false ^ (4*p^2) ≤ 16 * ‖kernel p z‖^2 := by
  let a := WalshProduct.coin z false ^ (4*p^2)
  have ha : 0 ≤ a := pow_nonneg (coin_nonneg _ _) _
  have h1 : a ≤ 1 := pow_le_one₀ (coin_nonneg _ _)
    (by linarith only [chord hz,sq_nonneg ‖1-z‖])
  have hu : (p:ℝ)^2 * ‖1-(damp p:ℂ)*z‖^2 * a ≤ 4 := by
    have hh : (p:ℝ)^2 * a * ‖1-z‖^2 ≤ 1 := drop_bound p hz
    linarith only [mul_le_mul_of_nonneg_right (upper hp hz) ha,hh,h1]
  change (p:ℝ)^2 * a ≤ _
  linarith only [mul_le_mul_of_nonneg_right (lower hp hz)
    (mul_nonneg (sq_nonneg (p:ℝ)) ha),mul_le_mul_of_nonneg_left hu (sq_nonneg ‖kernel p z‖)]

end

/-! ## A high moment at character orders just above the kernel length -/

section

variable {p t j w : ℕ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ

theorem kernel_mean (χ : Dual) (hj : 0 < j) (ho : j*p < addOrderOf χ) :
    (𝔼 x, ‖kernel p (χ x ^ j)‖^2) = ∑ a ∈ range p, (damp p ^ a)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect,Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,kernel,series,map_sum,map_pow,
    map_mul,Complex.conj_ofReal,mul_pow,← pow_mul,Finset.sum_mul,Finset.mul_sum,
    Finset.expect_sum_comm]
  have he (a b : ℕ) (ha : a ∈ range p) (hb : b ∈ range p) :
      (𝔼 x, ((damp p:ℂ)^a * χ x^(j*a)) * ((damp p:ℂ)^b * conj (χ x)^(j*b))) =
        if a = b then ((damp p:ℂ)^a)^2 else 0 := by
    simp only [mul_mul_mul_comm ((damp p:ℂ)^a) _ ((damp p:ℂ)^b),← Finset.mul_expect]
    rw [pair_mean χ ((Nat.mul_le_mul_left j (mem_range.mp ha).le).trans_lt ho)
      ((Nat.mul_le_mul_left j (mem_range.mp hb).le).trans_lt ho)]
    by_cases h : a = b
    · simp [h,sq]
    simp [Nat.mul_right_inj hj.ne',h]
  apply sum_congr rfl
  intro a ha
  rw [sum_congr rfl (fun b hb ↦ he b a hb ha)]
  simp [ha,pow_mul]

theorem high_moment (χ : Dual) (hj : 0 < j) (hp : 0 < p) (ho : j*p < addOrderOf χ) :
    (𝔼 x, WalshProduct.coin (χ x ^ j) false ^ (4*p^2)) ≤ 16 / p := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (p:ℝ)^2)
  rw [Finset.mul_expect]
  refine (expect_le_expect fun x _ ↦
    kernel_bound hp (z := χ x ^ j) (by rw [norm_pow,χ.norm_apply,one_pow])).trans ?_
  rw [← Finset.mul_expect,kernel_mean χ hj ho]
  have he : (∑ a ∈ range p, (damp p ^ a)^2) ≤ p := by
    have hh := damp_mem hp
    simpa using sum_le_sum (s := range p) (f := fun a ↦ (damp p ^ a)^2) (g := fun _ ↦ (1:ℝ))
      (fun _ _ ↦ pow_le_one₀ (pow_nonneg hh.1 _) (pow_le_one₀ hh.1 hh.2))
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 16)).trans_eq
    (by field_simp)

end

/-! ## Mean cost of one bit in a window of arbitrary compression -/

section

variable {p t j w : ℕ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ

def span (w : ℕ) := 256 * period w
def window (w : ℕ) := 2 * (4*(span w)^2)

theorem span_pos (hw : 0 < w) : 0 < span w := by unfold span period; positivity
theorem window_pos (hw : 0 < w) : 0 < window w := by unfold window; have := span_pos hw; positivity

theorem mark_mean (χ : Dual) (hw : 0 < w)
    (ho : period w * span w < addOrderOf χ) :
    (𝔼 x, mark w (window w) (χ x)) ≤ 1/16 := by
  have hp := span_pos hw
  unfold mark
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ ∈ range (period w), (16:ℝ)/span w := by
      refine sum_le_sum fun j hj ↦ ?_
      have he := high_moment χ (Nat.succ_pos j) hp
        ((Nat.mul_le_mul_right _ (mem_range.mp hj)).trans_lt ho)
      simpa only [WalshProduct.coin,sign,ite_false,Bool.false_eq_true,one_mul,
        window,pow_mul] using he
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hx : 0 < period w := by unfold period; positivity
      unfold span
      push_cast
      field_simp
      ring

theorem factor_mean (χ : Dual) (hw : 0 < w)
    (ho : period w * span w < addOrderOf χ) :
    (𝔼 x, factor w (window w) (χ x)) ≤ 1 + saving w/(8*(window w:ℝ)) := by
  have hp := saving_pos hw
  have hm := window_pos hw
  unfold factor
  rw [Finset.expect_add_distrib,Finset.expect_const univ_nonempty,← Finset.mul_expect]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (mark_mean χ hw ho)
    (by positivity : 0 ≤ 2*saving w / (window w:ℝ))).trans_eq ?_)
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshWindow
