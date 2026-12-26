import FormalProof4FHE.LWE.GSWOneCircularWalshProductCoin

/-! # High moments of the heavier binary outcome -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

section

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
variable {n r b t : ℕ}

theorem central_square (t : ℕ) :
    (t + 1 : ℝ) * (t.centralBinom : ℝ)^2 ≤ (4^t : ℝ)^2 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hm : (t + 1 : ℝ) * ↑(t+1).centralBinom =
        2 * (2*t + 1) * (t.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ t
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < (t + 1 : ℝ)^2 by positivity)
    rw [mul_left_comm,← mul_pow,hm,mul_pow,pow_succ]
    calc
      _ = (((t + 1 : ℝ)^2 * 4^2) * (t + 1) - (12*t + 8)) * (t.centralBinom:ℝ)^2 := by
        ring
      _ ≤ (((t + 1 : ℝ)^2 * 4^2) * (t + 1)) * (t.centralBinom:ℝ)^2 := by
        gcongr
        exact sub_le_self _ (by positivity)
      _ = ((t + 1 : ℝ)^2 * 4^2) * ((t + 1) * (t.centralBinom:ℝ)^2) := by ring
      _ ≤ ((t + 1 : ℝ)^2 * 4^2) * (4^t : ℝ)^2 := by gcongr
      _ = _ := by ring

theorem central_le (h : (16*b)^2 ≤ t) (hb : 0 < b) :
    (t.centralBinom:ℝ) / 4^t ≤ 1 / (16*b) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_comm,mul_pow]
  refine le_trans ?_ (central_square t)
  have hh : (16*(b:ℝ))^2 ≤ t := by exact_mod_cast h
  gcongr
  linarith

noncomputable def heavier (z : ℂ) := max (coin z true) (coin z false)

theorem heavier_le (z : ℂ) (i : Bool) : coin z i ≤ heavier z := by
  cases i
  · exact le_max_right _ _
  exact le_max_left _ _

theorem heavier_nonneg (z : ℂ) : 0 ≤ heavier z :=
  (coin_nonneg z false).trans (heavier_le z false)

theorem heavier_mean (χ : Dual) (ho : t < addOrderOf χ) (h : (16*b)^2 ≤ t) (hb : 0 < b) :
    (𝔼 x, heavier (χ x)^t) ≤ 1 / (8*b) := by
  have he (z : ℂ) : heavier z ^ t ≤ coin z true ^ t + coin z false ^ t := by
    rcases le_total (coin z true) (coin z false) with h'|h'
    · rw [heavier,max_eq_right h']
      exact le_add_of_nonneg_left (pow_nonneg (coin_nonneg _ _) _)
    rw [heavier,max_eq_left h']
    exact le_add_of_nonneg_right (pow_nonneg (coin_nonneg _ _) _)
  refine (Finset.expect_le_expect (fun x _ ↦ he (χ x))).trans ?_
  rw [Finset.expect_add_distrib,moment_exact ho,moment_exact ho]
  refine (add_le_add (central_le h hb) (central_le h hb)).trans_eq ?_
  field_simp
  ring

theorem product_mean {I A R : Type} [DecidableEq I] [Fintype I] [Fintype A] [Semifield R] [CharZero R]
    (f : I → A → R) :
    (𝔼 x : I → A, ∏ i, f i (x i)) = ∏ i, 𝔼 z, f i z := by
  rw [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum f]
  simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fun,Nat.cast_pow]

/-- A common upper bound for the product on every set of at least r coordinates.
The set can depend on the whole table as well as the character. -/
noncomputable def envelope (r t : ℕ) (z : Fin n → ℂ) : ℝ :=
  (∏ i, (1 + 8 * heavier (z i)^t)) / 8^r

theorem envelope_nonneg (z : Fin n → ℂ) : 0 ≤ envelope r t z := by
  have hi := heavier_nonneg
  unfold envelope
  refine div_nonneg (Finset.prod_nonneg ?_) (by positivity)
  exact fun i _ ↦ add_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg (hi _) _))

theorem product_le (z : Fin n → ℂ) (I : Finset (Fin n)) (hr : r ≤ I.card) :
    (∏ i ∈ I, heavier (z i))^t ≤ envelope r t z := by
  have hs i := pow_nonneg (heavier_nonneg (z i)) t
  rw [envelope,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (∏ i ∈ I, heavier (z i))^t * 8^I.card := by
      have hp : 0 ≤ ∏ i ∈ I, heavier (z i) := Finset.prod_nonneg fun _ _ ↦ heavier_nonneg _
      gcongr
      norm_num
    _ = ∏ i ∈ I, 8 * heavier (z i)^t := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow,mul_comm]
    _ ≤ ∏ i ∈ I, (1 + 8 * heavier (z i)^t) :=
      Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (by norm_num) (hs i))
        (fun _ _ ↦ le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ I)
      · exact fun i _ ↦ add_nonneg zero_le_one (mul_nonneg (by norm_num) (hs i))
      exact fun i _ _ ↦ le_add_of_nonneg_right (mul_nonneg (by norm_num) (hs i))

theorem envelope_mean (χ : Dual) (ho : t < addOrderOf χ) (h : (16*b)^2 ≤ t)
    (hb : 0 < b) (hr : n ≤ b*r) :
    (𝔼 T : Fin n → G, envelope r t (χ ∘ T)) ≤ (1/2:ℝ)^r := by
  have he : (𝔼 x, (1 + 8 * heavier (χ x)^t)) ≤ Real.exp (1 / b) := by
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      ← Finset.mul_expect,add_comm]
    apply le_trans _ (Real.add_one_le_exp _)
    gcongr
    exact ((mul_le_mul_of_nonneg_left (heavier_mean χ ho h hb) (by norm_num : (0:ℝ) ≤ 8))).trans_eq
      (by field_simp)
  have hp : 0 ≤ 𝔼 x, (1 + 8 * heavier (χ x)^t) :=
    Finset.expect_nonneg fun _ _ ↦ add_nonneg zero_le_one
      (mul_nonneg (by norm_num) (pow_nonneg (heavier_nonneg _) _))
  simp only [envelope,Function.comp_apply]
  rw [← Finset.expect_div,product_mean (fun (_ : Fin n) x ↦ 1 + 8 * heavier (χ x)^t),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp he n) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul]
  have hl : (n:ℝ)*(1/b) ≤ r := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hr
  have hh : Real.exp (n*(1/(b:ℝ))) ≤ 4^r := by
    refine (Real.exp_le_exp.mpr hl).trans ?_
    rw [← mul_one (r:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans_eq (by rw [← div_pow]; norm_num)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct
