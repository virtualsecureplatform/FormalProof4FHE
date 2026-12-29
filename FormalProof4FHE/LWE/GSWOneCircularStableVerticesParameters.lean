import FormalProof4FHE.LWE.GSWOneCircularCleanTrialsSecurity

/-! # Sample size and trial count for a stable vertex record -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StableVertices
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (rounds)
open PrecisionBudget (span)
open FreeSet (amount)
open ExposedGroups (loss)
open CleanTrials (depth)
open StableRecords (order)

/-! ## Paying for the last terms of the centered expansion -/

section
variable (c a k : ℕ)
local notation "K" => (k+1)
local notation "L" => span k
local notation "m" => amount k
local notation "n" => order (c+1) a k
local notation "u" => (a+3)*(span k+1)
local notation "t" => (2^(order c a k):ℕ)

theorem volume : ∀ᶠ i in atTop, (2 * order (c+1) a i)^(amount i) ≤ i+1 := by
  let C := 2*(c+1)*(a+3)
  filter_upwards [FreeSet.growing.eventually (eventually_polynomial_lt
    ((Polynomial.C C + (Polynomial.X + 1)) * (128 * Polynomial.X^3))),
    FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  have hs : span i ≠ 0 := by
    intro h
    simp [rounds,h] at hr
  have hc : C ≤ 2^C := (Nat.lt_two_pow_self).le
  have ht : span i + 1 ≤ 2^(rounds i+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hp : 2 * order (c+1) a i ≤ 2^(C+(rounds i+1)) := by
    rw [pow_add,order,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul hc ht
  have he : (C+(rounds i+1))*amount i ≤ 2^(rounds i) := by
    simpa only [amount,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_one] using hi.le
  refine (Nat.pow_le_pow_left hp _).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (he.trans (Nat.pow_log_le_self 2 hs))).trans
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i))

theorem large (hk : FreeSet.Ready k) : m ≤ n := by
  have h₁ : L + 1 ≤ u := Nat.le_mul_of_pos_left _ (by omega)
  exact hk.2.2.trans ((Nat.le_succ _).trans
    (h₁.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))))

theorem trial_limit : t ≤ (2*K)^(c*(a+3)) := by
  have he : 2^L ≤ K := Nat.pow_log_le_self _ (Nat.succ_ne_zero k)
  rw [order,← mul_assoc,mul_comm (c*(a+3)),pow_mul,pow_succ' _ L]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ he) _

theorem trials {q : ℝ} (hc : 4 ≤ (2*q)^(c+1)) :
    (2:ℝ)^u ≤ (t:ℝ) * q^n := by
  have he : (2:ℝ)^u * 2^u ≤ (2*q)^n := by
    rw [← mul_pow,order,pow_mul (2*q) (c+1)]
    exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2*2) (by norm_num; exact hc) _
  have h : n = u + order c a k := by unfold order; ring
  rw [mul_pow,show (2:ℝ)^n = 2^u * 2^(order c a k) by rw [h,pow_add],mul_assoc] at he
  push_cast
  exact le_of_mul_le_mul_left he (by positivity)

end

/-! ## Fitting the trial costs and the exceptional terms into the target error -/

section
variable (c a k : ℕ)
local notation "K" => (k+1)
local notation "L" => span k
local notation "m" => amount k
local notation "n" => order (c+1) a k
local notation "u" => (a+3)*(span k+1)
local notation "t" => (2^(order c a k):ℕ)

noncomputable def powerPoly : Polynomial ℕ :=
  (2*(Polynomial.X+1))^((c+1)*(a+3))

noncomputable def enlarged (P : Polynomial ℕ) :=
  P + powerPoly c a * ((Polynomial.X+1)*(P+2)+2)

noncomputable def multiplier : Polynomial ℕ := 2*(powerPoly c a)^2

theorem polynomial :
    t ≤ 2^n ∧ 2^n ≤ (powerPoly c a).eval k := by
  have h : n = order c a k + u := by unfold order; ring
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  simpa only [powerPoly,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat] using trial_limit (c+1) a k

theorem circuit (P : Polynomial ℕ) (hs : n ≤ K) :
    depth n (P.eval k) t ≤ (enlarged c a P).eval k := by
  simp only [enlarged,depth,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_one,Polynomial.eval_X]
  obtain ⟨h₁,h₂⟩ := polynomial c a k
  exact Nat.add_le_add_left (Nat.mul_le_mul (h₁.trans h₂)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)) _

theorem tail (hk : 5 ≤ K) (hv : (2*n)^m ≤ K) :
    (4*(2*(n:ℝ))^m+1)/2^u ≤ 1/(k+1:ℝ)^(a+1) := by
  have h₁ : (2*(n:ℝ))^m ≤ k+1 := by exact_mod_cast hv
  have h₂ : (5:ℝ) ≤ k+1 := by exact_mod_cast hk
  have hx : (k+1:ℝ) ≤ 2^(L+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
  have hd : (k+1:ℝ)^(a+3) ≤ 2^u := by
    rw [mul_comm (a+3),pow_mul]
    exact pow_le_pow_left₀ (by positivity) hx _
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ hd
  rw [show a+3 = 2+(a+1) by omega,pow_add _ 2 (a+1)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem price {δ ρ : ℝ} (hd : 0 ≤ δ) (hk : 5 ≤ K) (hv : (2*n)^m ≤ K) :
    2 * ((t:ℝ) * (loss k n δ / 2^n)) + (1/2^u + ρ) ≤
      1/(k+1:ℝ)^(a+1) + (↑((multiplier c a).eval k)*δ + ρ) := by
  have he : (2:ℝ)^n = (t:ℝ) * 2^u := by
    push_cast
    rw [← pow_add,show n = order c a k + u by unfold order; ring]
  have hm : 2 * ((t:ℝ) * (2:ℝ)^n) ≤ ↑((multiplier c a).eval k) := by
    obtain ⟨h₁,h₂⟩ := polynomial c a k
    simp only [multiplier,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat]
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul (h₁.trans h₂) h₂)
  calc
    _ = (4*(2*(n:ℝ))^m+1)/2^u + (2*((t:ℝ)*2^n)*δ + ρ) := by
      have ht : (0:ℝ) < t := by positivity
      rw [loss,he]
      field_simp
      ring
    _ ≤ _ := add_le_add (tail c a k hk hv)
      (add_le_add (mul_le_mul_of_nonneg_right hm hd) le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.StableVertices
