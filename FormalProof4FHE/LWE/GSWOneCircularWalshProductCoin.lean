import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Nat.Choose.Central
import FormalProof4FHE.LWE.GSWOneCircularNativeCubeDisclosure

/-! # Binary probabilities from additive characters -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

section

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ

omit [Fintype G] in
/-- The only characters preserved by averaging over multiples of
2^h have order dividing 2^h. -/
theorem high_order {χ : Dual} {h w : ℕ} (hg : ∀ x : G, (2^w : ℕ) • x = 0)
    (hn : (2^h : ℕ) • χ ≠ 0) : 2^h < addOrderOf χ := by
  have hd : addOrderOf χ ∣ 2^w := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    ext x
    rw [AddChar.nsmul_apply,← χ.map_nsmul_eq_pow,hg]
    simp
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hil : h < i := by
    by_contra! ht
    exact hn (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hi ▸ pow_dvd_pow 2 ht))
  rw [hi]
  exact Nat.pow_lt_pow_right (by decide) hil

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

noncomputable def coin (z : ℂ) (b : Bool) : ℝ := ‖(1 + sign b * z) / 2‖ ^ 2

theorem coin_nonneg (z : ℂ) (b : Bool) : 0 ≤ coin z b := sq_nonneg _

theorem coin_sum {z : ℂ} (hz : ‖z‖ = 1) : ∑ b, coin z b = 1 := by
  have hs : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq,hz,one_pow]
  rw [Fintype.sum_bool]
  norm_num [coin,sign,norm_div,div_pow,← Complex.normSq_eq_norm_sq,
    Complex.normSq_add,Complex.normSq_sub,hs,sub_eq_add_neg]
  ring

theorem unit_pow (z : ℂ) (hz : ‖z‖ = 1) (t : ℕ) :
    (‖1 + z‖ ^ 2 : ℝ) ^ t = ((1 + z) ^ (2*t) * (conj z)^t : ℂ) := by
  have he : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,pow_mul,← mul_pow]
  congr 1
  rw [map_add,map_one,sq,mul_assoc,add_mul _ _ (conj z),he,one_mul,add_comm (conj z)]

theorem orthogonal {χ : Dual} {j t : ℕ} (ho : t < addOrderOf χ)
    (hj : j ≤ 2*t) (hn : j ≠ t) :
    (𝔼 x, χ x ^ j * (conj (χ x))^t) = 0 := by
  have he : j • χ ≠ t • χ := by
    intro e
    rcases lt_or_gt_of_ne hn with hx | hx
    · have hd : addOrderOf χ ∣ t-j :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
          apply add_right_cancel (b := j • χ)
          rw [← add_smul,Nat.sub_add_cancel hx.le,zero_add]
          exact e.symm)
      have := Nat.le_of_dvd (by omega : 0 < t-j) hd
      omega
    have hd : addOrderOf χ ∣ j-t :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        apply add_right_cancel (b := t • χ)
        rw [← add_smul,Nat.sub_add_cancel hx.le,zero_add]
        exact e)
    have := Nat.le_of_dvd (by omega : 0 < j-t) hd
    omega
  have h := AddChar.expect_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr he)
  refine Eq.trans (Finset.expect_congr rfl fun x _ ↦ ?_) h
  simp [sub_eq_add_neg,AddChar.add_apply,AddChar.neg_apply,AddChar.nsmul_apply,
    AddChar.map_neg_eq_conj]

theorem moment_term {χ : Dual} {t : ℕ} (ho : t < addOrderOf χ) (b : Bool) (j : ℕ)
    (hj : j ≤ 2*t) :
    (𝔼 x, (sign b * χ x)^j * conj (sign b * χ x)^t) = if j = t then 1 else 0 := by
  by_cases he : j = t
  · subst j
    rw [ite_eq_left rfl]
    refine Eq.trans (Finset.expect_congr rfl ?_) (Finset.expect_const Finset.univ_nonempty _)
    intro x _
    have hz : ‖sign b * χ x‖ = 1 := by cases b <;> simp [sign,χ.norm_apply]
    rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [ite_eq_right he]
  have hk (x) :
      (sign b * χ x)^j * conj (sign b * χ x)^t =
        sign b^j * conj (sign b)^t * (χ x ^ j * conj (χ x)^t) := by
    rw [map_mul,mul_pow,mul_pow]
    ring
  simp only [hk,← Finset.mul_expect,orthogonal ho hj he,mul_zero]

theorem moment_exact {χ : Dual} {t : ℕ} (ho : t < addOrderOf χ) (b : Bool) :
    (𝔼 x, coin (χ x) b ^ t) = (t.centralBinom : ℝ) / 4 ^ t := by
  have hu (x) : (↑(coin (χ x) b ^ t) : ℂ) =
      (sign b * χ x + 1)^(2*t) * conj (sign b * χ x)^t / 4^t := by
    have hz : ‖sign b * χ x‖ = 1 := by cases b <;> simp [sign,χ.norm_apply]
    rw [coin,norm_div,div_pow,div_pow,Complex.ofReal_div,Complex.ofReal_pow,unit_pow _ hz,
      add_comm _ (1:ℂ)]
    norm_num
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect]
  simp only [hu,← Finset.expect_div,add_pow,one_pow,mul_one,Finset.sum_mul,
    Finset.expect_sum_comm]
  have hs (j : ℕ) (hj : j ∈ Finset.range (2*t+1)) :
      (𝔼 x, (sign b * χ x)^j * ↑((2*t).choose j) * conj (sign b * χ x)^t) =
        if j = t then (t.centralBinom : ℂ) else 0 := by
    simp only [mul_right_comm _ (↑((2*t).choose j) : ℂ),← Finset.expect_mul,
      moment_term ho b j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    split
    · next e => rw [e,one_mul,Nat.centralBinom_eq_two_mul_choose]
    rw [zero_mul]
  rw [Finset.sum_congr rfl hs,Finset.sum_ite_eq',ite_eq_left (by simp; omega)]
  norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct
