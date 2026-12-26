module

public import FormalProof4FHE.TFHE.PBSKeySampling
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! Exact counts of sparse complements of the two secret weights.
The coefficient of X^j counts keys with j zero coordinates. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Exact
open Polynomial
open scoped BigOperators

noncomputable section
def pg (m : ℕ) : ℕ[X] := (1+X)^630 * (2+X)^m

theorem diff (m : ℕ) :
    let p := pg m
    let q := derivative p
    C 2*q + C 3*(X*q) + X*(X*q) = C (1260+m)*p + C (630+m)*(X*p) := by
  dsimp only [pg]
  rw [derivative_mul, derivative_pow, derivative_pow]
  simp only [map_add, derivative_one, derivative_X, derivative_ofNat,
    zero_add, mul_one, Nat.cast_id, map_ofNat]
  have h : (C m : ℕ[X]) * (2+X)^(m-1) * (2+X) = C m * (2+X)^m := by
    cases m with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  have hh : (1 + X : ℕ[X])^630 = (1 + X)^ (630-1) * (1+X) := pow_succ _ 629
  calc
    _ = (C m * (2+X)^(m-1) * (2+X)) * (1+X)^631 +
      630 * (1+X)^630 * (2+X)^m * (2+X) := by
        rw [show (1 + X : ℕ[X])^631 = (1+X)^630 * (1+X) by rw [pow_succ], hh]
        generalize (1 + X : ℕ[X])^(630-1) = a
        ring
    _ = _ := by
      rw [h, show (1 + X : ℕ[X])^631 = (1+X)^630 * (1+X) by rw [pow_succ]]
      generalize (1+X : ℕ[X])^630 = a
      ring

def prev (p : ℕ[X]) (k : ℕ) := (X*p).coeff k

theorem next (m k : ℕ) :
    let p := pg m
    ((1260+m)*p.coeff k + (630+m)*prev p k - (3*k*p.coeff k + (k-1)*prev p k)) /
      (2*(k+1)) = p.coeff (k+1) := by
  have h := congrArg (fun f : ℕ[X] => f.coeff k) (diff m)
  dsimp only at h ⊢
  have he (j : ℕ) : (X*derivative (pg m)).coeff j = j * (pg m).coeff j := by
    cases j <;> simp [coeff_derivative, mul_comm]
  have hf : (X*(X*derivative (pg m))).coeff k = (k-1)*prev (pg m) k := by
    cases k <;> simp [prev, he]
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, hf, he, coeff_derivative,
      coeff_add, coeff_C_mul, coeff_C_mul] at h
  unfold prev at *
  simp only [Nat.cast_id] at h
  rw [← h, mul_assoc 3 k, add_assoc (2 * _), Nat.add_sub_cancel,
    mul_comm ((pg m).coeff (k+1)), ← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]

theorem iterate (m n k acc : ℕ) :
    counts m n k (prev (pg m) k) ((pg m).coeff k) acc =
      acc + ∑ i ∈ Finset.range n, (pg m).coeff (k+i) := by
  induction n generalizing k acc with
  | zero => simp [counts]
  | succ n ih =>
    rw [counts, next, ← show prev (pg m) (k+1) = (pg m).coeff k by simp [prev],
      ih, Finset.sum_range_succ']
    simp only [prev, coeff_X_mul, Nat.add_zero, Nat.add_right_comm k 1, ← Nat.add_assoc]
    omega

theorem count_eq (m n : ℕ) : tail m n = ∑ i ∈ Finset.range n, (pg m).coeff i := by
  have h := iterate m n 0 0
  have hc : (pg m).coeff 0 = 2^m := by
    change constantCoeff (pg m) = _
    simp only [pg, map_mul, map_pow, map_add, map_one, map_ofNat,
      show constantCoeff (X : ℕ[X]) = 0 from coeff_X_zero, add_zero, one_pow, one_mul]
  rw [hc] at h
  simpa [prev, tail] using h

open Words Projected

def zeros {ι : Type} [Fintype ι] (f : ι → ℕ) := ∑ i, (1 - f i)

def bz (x : BinaryKey) := zeros (fun i => (selector (x i)).natAbs)
def tz (y : TernaryKey) := zeros (fun i => ((y i).val - 1 : ℤ).natAbs)

theorem binary : (∑ x : BinaryKey, (X : ℕ[X]) ^ bz x) = pg 0 := by
  unfold bz zeros
  simp only [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (κ := fun _ : RoundIdx => Bool)
    (fun _ b => (X : ℕ[X]) ^ (1 - (selector b).natAbs))]
  simp [selector, pg, stock, tfhepp]

theorem ternary : (∑ y : TernaryKey, (X : ℕ[X]) ^ tz y) = (2+X)^394 := by
  unfold tz zeros
  simp only [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Suffix => Fin 3)
    (fun _ b => (X : ℕ[X]) ^ (1 - ((b.val:ℤ)-1).natAbs))]
  norm_num [Fin.sum_univ_succ, Suffix, switched, copied, stock, tfhepp]
  rw [show (1 + (X + 1) : ℕ[X]) = 2 + X by ring]

private theorem product_count {α β : Type} [Fintype α] [Fintype β]
    (f : α → ℕ) (g : β → ℕ) (m : ℕ)
    (hf : (∑ a, (X : ℕ[X]) ^ f a) = pg 0)
    (hg : (∑ b, (X : ℕ[X]) ^ g b) = (2+X)^m) :
    (∑ v : α × β, (X : ℕ[X]) ^ (f v.1 + g v.2)) = pg m := by
  simp only [Fintype.sum_prod_type, pow_add, ← Finset.mul_sum, ← Finset.sum_mul, hf, hg]
  simp [pg]

theorem joint : (∑ v : BinaryKey × TernaryKey, (X : ℕ[X]) ^ (bz v.1 + tz v.2)) = pg 394 :=
  product_count bz tz 394 binary ternary

theorem probability {α : Type} [Fintype α] [Nonempty α] (z : α → ℕ) (m n : ℕ)
    (h : (∑ a, (X : ℕ[X]) ^ z a) = pg m) :
    (𝔼 a, flag (z a < n)) = (tail m n : ℝ) / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card, count_eq, ← h]
  simp only [finsetSum_coeff, coeff_X_pow]
  rw [Finset.sum_comm (s := Finset.range n)]
  simp [flag]
  rw [← Finset.sum_boole (R := ℝ) (fun x => z x < n) Finset.univ]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : z x < n <;> simp [e]

theorem bc (x : BinaryKey) : lowWeight x + bz x = 630 := by
  unfold lowWeight bz zeros
  rw [← Finset.sum_add_distrib]
  have h (b : Bool) : (selector b).natAbs + (1 - (selector b).natAbs) = 1 := by cases b <;> rfl
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rfl

theorem tc (x : TernaryKey) : ternaryWeight x + tz x = 394 := by
  unfold ternaryWeight tz zeros
  rw [← Finset.sum_add_distrib]
  have h (b : Fin 3) : ((b.val:ℤ)-1).natAbs + (1 - ((b.val:ℤ)-1).natAbs) = 1 := by omega
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rfl

private theorem cast_bound {x y : ℕ} (h : x*2^45 ≤ y) : (x:ℝ)*2^45 ≤ (y:ℝ) := by
  exact_mod_cast h

set_option exponentiation.threshold 1200
set_option maxRecDepth 8000
theorem low : (𝔼 k : BinaryKey, flag (409 < lowWeight k)) ≤ 1/2^45 := by
  have he (x : BinaryKey) : 409 < lowWeight x ↔ bz x < 221 := by have := bc x; omega
  simp_rw [he]
  rw [probability _ _ _ binary]
  have hc : Fintype.card BinaryKey = 2^630 := by simp [BinaryKey, stock, tfhepp]
  rw [hc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact cast_bound checks.1

theorem high :
    (𝔼 x : BinaryKey, 𝔼 y : TernaryKey, flag (694 < lowWeight x + ternaryWeight y)) ≤ 1/2^45 := by
  have he (x : BinaryKey) (y : TernaryKey) :
      694 < lowWeight x + ternaryWeight y ↔ bz x + tz y < 330 := by
    have := bc x; have := tc y; omega
  have h := probability (fun v : BinaryKey × TernaryKey => bz v.1 + tz v.2) 394 330 joint
  rw [← Finset.univ_product_univ, Finset.expect_product] at h
  simp_rw [he]
  rw [h]
  have hc : Fintype.card (BinaryKey × TernaryKey) = 2^630*3^394 := by
    simp [BinaryKey, TernaryKey, Suffix, stock, tfhepp, switched, copied]
  rw [hc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact cast_bound checks.2

theorem key_tail :
    (uniform Base).real {b | ¬ FitsKey Gates.tight (baseSetup b)} ≤ 1/2^44 := by
  rw [uniform_mean]
  refine le_trans (b := 𝔼 b : Base, (flag (409 < lowWeight b.1) +
    flag (694 < lowWeight b.1 + ternaryWeight b.2.1))) ?_ ?_
  · apply Finset.expect_le_expect
    intro b _
    apply flag_union
    intro h
    by_contra! hn
    apply h
    refine ⟨hn.1, ?_⟩
    rw [high_split]
    exact hn.2
  rw [Finset.expect_add_distrib]
  have h₀ : (𝔼 b : Base, flag (409 < lowWeight b.1)) ≤ 1/2^45 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simpa only [Fintype.expect_const] using low
  have h₁ : (𝔼 b : Base, flag (694 < lowWeight b.1 + ternaryWeight b.2.1)) ≤ 1/2^45 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    have he (x : BinaryKey) :
        (𝔼 y : TernaryKey × (Suffix → Word) × SwitchMasks,
          flag (694 < lowWeight x + ternaryWeight y.1)) =
        𝔼 v : TernaryKey, flag (694 < lowWeight x + ternaryWeight v) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Fintype.expect_const]
    simp_rw [he]
    exact high
  exact (add_le_add h₀ h₁).trans (by norm_num)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Exact
