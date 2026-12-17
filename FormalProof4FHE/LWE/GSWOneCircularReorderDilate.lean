import FormalProof4FHE.LWE.GSWOneCircularReorderThreshold

/-! # Cancelling selected orders by changing the replacement rate -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Filter
open scoped Topology

theorem sparse_constant (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (J : Finset ℕ) (hj : ∀ j ∈ J, q^j ≤ 1/2)
    (a : ℝ) (c : ℕ → ℝ) (b : ℝ)
    (he : ∀ x ∈ Set.Icc (q^J.card) 1, |a - ∑ j ∈ J, c j * x^j| ≤ b) :
    |a| ≤ 3^J.card * b := by
  induction J using Finset.induction_on generalizing c b with
  | empty => simpa using he 1 (by simp)
  | @insert i J hi ih =>
    have hp : 0 ≤ q^i := pow_nonneg hq.1 _
    have hl : q^i ≤ 1/2 := hj i (Finset.mem_insert_self _ _)
    have hd : 0 < 1-q^i := by linarith
    rw [Finset.card_insert_of_notMem hi] at he ⊢
    rw [pow_succ (3:ℝ),mul_assoc]
    refine ih (fun j h ↦ hj j (Finset.mem_insert_of_mem h))
      (fun j ↦ c j * (q^j-q^i) / (1-q^i)) _ ?_
    intro x hx
    have ha := he x ⟨(pow_le_pow_of_le_one hq.1 hq.2 (Nat.le_succ _)).trans hx.1,hx.2⟩
    have hb := he (q*x) ⟨by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hx.1 hq.1,
      (mul_le_of_le_one_right hq.1 hx.2).trans hq.2⟩
    rw [Finset.sum_insert hi] at ha hb
    have eq : (1-q^i) * (a - ∑ j ∈ J, c j * (q^j-q^i) / (1-q^i) * x^j) =
        (a - (c i*(q*x)^i + ∑ j ∈ J, c j*(q*x)^j)) -
        q^i * (a - (c i*x^i + ∑ j ∈ J, c j*x^j)) := by
      rw [mul_sub,Finset.mul_sum]
      have hh : (∑ j ∈ J, (1-q^i) * (c j * (q^j-q^i) / (1-q^i) * x^j)) =
          (∑ j ∈ J, c j*(q*x)^j) - q^i * ∑ j ∈ J, c j*x^j := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc,mul_div_cancel₀ _ hd.ne',mul_pow]
        ring
      rw [hh,mul_pow]
      ring
    apply le_of_mul_le_mul_left _ hd
    conv_lhs => lhs; rw [← abs_of_pos hd]
    rw [← abs_mul,eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hp]
    refine (add_le_add hb (mul_le_mul_of_nonneg_left ha hp)).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) ((abs_nonneg _).trans ha)]

theorem sparse_bound {u : ℕ} (hu : 2 ≤ u) (J : Finset ℕ)
    (hj : ∀ j ∈ J, reach u < j) (hc : 4*J.card ≤ u)
    (a : ℝ) (c : ℕ → ℝ) (b : ℝ)
    (he : ∀ x ∈ Set.Icc (3/4:ℝ) 1, |a - ∑ j ∈ J, c j * x^j| ≤ b) :
    |a| ≤ 3^J.card * b := by
  have h : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hz : (0:ℝ) < u := by linarith
  let q : ℝ := 1 - (u:ℝ)⁻¹
  have hq : q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)),sub_le_self _ (by positivity)⟩
  refine sparse_constant q hq J ?_ a c b ?_
  · intro j hJ
    have hl : u ≤ j := by
      have ht : 1 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by decide) (by simpa)
      exact (Nat.le_mul_of_pos_right u ht).trans (hj j hJ).le
    refine (pow_le_pow_of_le_one hq.1 hq.2 hl).trans ?_
    have hm := one_add_mul_le_pow (show -2 ≤ (u:ℝ)⁻¹ by have := inv_pos.mpr hz; linarith) u
    rw [mul_inv_cancel₀ hz.ne'] at hm
    have ha : (q*(1+(u:ℝ)⁻¹))^u ≤ 1 := pow_le_one₀
      (mul_nonneg hq.1 (by positivity)) (by unfold q; nlinarith [sq_nonneg (u:ℝ)⁻¹])
    rw [mul_pow] at ha
    linarith [mul_le_mul_of_nonneg_left hm (pow_nonneg hq.1 u)]
  · intro x hx
    have ht : 4*(J.card:ℝ) ≤ u := by exact_mod_cast hc
    have hm := one_add_mul_le_pow (show -2 ≤ -(u:ℝ)⁻¹ by linarith [show 0 ≤ 1 - (u:ℝ)⁻¹ from hq.1]) J.card
    have hr : (J.card:ℝ)/u ≤ 1/4 := (div_le_iff₀ hz).mpr (by linarith)
    rw [div_eq_mul_inv] at hr
    refine he x ⟨le_trans ?_ hx.1,hx.2⟩
    unfold q
    rw [sub_eq_add_neg]
    linarith

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
