import FormalProof4FHE.LWE.GSWOneCircularNativeCubeQueries

/-! # The effect of using low bits of a uniform offset -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCube
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open Parity (walsh flipBy)
variable {n r : ℕ}
local notation "Fn" => Bits n → ℝ

open LeftoverHash (binarySubsetSum)
open NativeBias (stepRow step_difference table_add sampleAt)
variable {G : Type} [AddCommGroup G]
variable {m : ℕ} {ι : Bits n → Bits m}
local notation "Rows" => Fin m → G

variable [Fintype G]
local notation "K" => (Fintype.card G : ℝ)
open NativeBias (deviation integrate correlated independentMean deviation_bound)

def Representative (r : ℕ) (D : G → G) := ∀ y, ∃ h, y = D y + (2^r : ℕ) • h

theorem deviation_balanced (D : G → G) (hD : Representative r D) :
    Balanced r (NativeBias.deviation D) := by
  intro x
  simp only [NativeBias.deviation,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [sub_eq_zero,Finset.expect_comm]
  calc
    _ = 𝔼 y : G, 𝔼 a : G, if x + (2^r : ℕ) • a = y then (1:ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro y _
      obtain ⟨h,hh⟩ := hD y
      apply Fintype.expect_equiv (Equiv.addRight h)
      intro a
      rw [Equiv.coe_addRight,smul_add,← add_assoc]
      congr 1
      exact propext ⟨fun he ↦ by rw [he,← hh],fun he ↦ add_right_cancel (he.trans hh)⟩
    _ = _ := by rw [Finset.expect_comm]; simp

theorem adaptive (hι : PullsBack G ι) (f : G → ℝ) (hf : Balanced (r+1) f) (hb : ∀ x, |f x| ≤ 1)
    (W : Fn) (hw : ∀ s, |W s| ≤ 1)
    (J : (Rows) → G → Bits m → ℝ) {B : ℝ} (h : ∀ T z, Dual r B (J T z ∘ ι)) :
    (𝔼 T, 𝔼 z, 𝔼 s, sampleAt f T z (ι s) * W s * J T z (ι s))^(2^(r+1)) ≤
      loss n (r+1) * B^(2^(r+1)) := by
  have hp : 0 ≤ B^(2^(r+1)) := by rw [pow_succ,pow_mul]; exact sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weighted_bound hι f hf hb W hw) hp)
  simp only [Finset.expect_mul]
  refine (mean_power _ _).trans (Finset.expect_le_expect fun T _ ↦ ?_)
  exact (mean_power _ _).trans (Finset.expect_le_expect fun z _ ↦ dual_power (h T z) _)

theorem offset_comparison (hι : PullsBack G ι) (D : G → G) (hD : Representative (r+1) D)
    (W : Bits n → ℝ) (hw : ∀ s, |W s| ≤ 1)
    (J : (Rows) → G → Bits m → ℝ) {B : ℝ} (h : ∀ T z, Dual r B (J T z ∘ ι)) :
    ((𝔼 T, 𝔼 s, 𝔼 r, W s * J T (binarySubsetSum T (ι s) + D r) (ι s)) - 𝔼 T, 𝔼 s, 𝔼 z, W s * J T z (ι s))^(2^(r+1)) ≤
      loss n (r+1) * (K * B)^(2^(r+1)) := by
  have he (T : Rows) :
      K * (𝔼 z, 𝔼 s, sampleAt (NativeBias.deviation D) T z (ι s) * W s * J T z (ι s)) =
      (𝔼 s, 𝔼 r, W s * J T (binarySubsetSum T (ι s) + D r) (ι s)) - 𝔼 s, 𝔼 z, W s * J T z (ι s) := by
    rw [Finset.expect_comm,Finset.mul_expect,← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro s _
    simp only [sampleAt,mul_assoc]
    exact integrate D _ (fun z ↦ W s * J T z (ι s))
  rw [← Finset.expect_sub_distrib]
  simp_rw [← he,← Finset.mul_expect]
  rw [mul_pow,mul_pow]
  convert mul_le_mul_of_nonneg_left
    (adaptive hι _ (deviation_balanced D hD) (deviation_bound D) W hw J h)
    (show 0 ≤ K^(2^(r+1)) by positivity) using 1
  ring

theorem absolute_comparison (hι : PullsBack G ι) (D : G → G) (hD : Representative (r+1) D)
    (J : (Rows) → G → Bits m → ℝ) {B : ℝ} (h : ∀ T z, Dual r B (J T z ∘ ι)) :
    (𝔼 s, |correlated D J (ι s) - independentMean J (ι s)|)^(2^(r+1)) ≤
      loss n (r+1) * (K * B)^(2^(r+1)) := by
  let W := fun s ↦ if correlated D J (ι s) - independentMean J (ι s) < 0 then (-1:ℝ) else 1
  have hw (s) : |W s| ≤ 1 := by unfold W; split <;> norm_num
  refine le_trans ?_ (offset_comparison hι D hD W hw J h)
  rw [Finset.expect_comm,Finset.expect_comm
    (f := fun T s ↦ 𝔼 z, W s * J T z (ι s)),← Finset.expect_sub_distrib]
  refine le_of_eq ?_
  congr 1
  apply Finset.expect_congr rfl
  intro s _
  simp only [← Finset.mul_expect,← mul_sub]
  change |correlated D J (ι s) - independentMean J (ι s)| =
    W s * (correlated D J (ι s) - independentMean J (ι s))
  unfold W
  split
  next ha => rw [abs_of_neg ha, neg_one_mul]
  next ha => rw [abs_of_nonneg (le_of_not_gt ha),one_mul]

end

/-! ## An explicit rate for a variable cube dimension -/

theorem geometric (m : ℕ) (hm : 0 < m) : (1 - 1/(m:ℝ))^m ≤ 1/2 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 ≤ 1 - 1/(m:ℝ) :=
    sub_nonneg.mpr (div_le_self zero_le_one h)
  have hp : (2:ℝ) ≤ (1 + 1/(m:ℝ))^m := by
    refine le_trans ?_ (one_add_mul_le_pow (show (-2:ℝ) ≤ 1/m from le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) m)
    rw [mul_one_div,div_self (by positivity)]; norm_num
  rw [le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left hp (pow_nonneg hx _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hx (by positivity)) (by nlinarith [sq_nonneg (1/(m:ℝ))])

def Room (n h g b k : ℕ) := 2^h * 2^h * (g+b+k+1) ≤ n

theorem rate {n h g b k : ℕ} (hR : Room n h g b k) :
    loss n h * ((2:ℝ)^g * 2^b)^(2^h) ≤ ((1/2:ℝ)^k)^(2^h) := by
  let m := 2^h
  have hm : 0 < m := by unfold m; positivity
  have hmi : h ≤ m := Nat.lt_two_pow_self.le
  have hx : (1:ℝ) ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  have hz : (1 - 1/(2:ℝ)^h)^m ≤ 1/2 := by
    simpa only [m,Nat.cast_pow,Nat.cast_ofNat] using geometric m hm
  have hn : m * (h + (g+b+k)*m) ≤ n := by
    refine le_trans ?_ hR
    change _ ≤ m*m*(g+b+k+1)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_add m _ 1,mul_one,mul_comm m]
    omega
  have hd := pow_le_pow_of_le_one
    (sub_nonneg.mpr (div_le_self (show (0:ℝ) ≤ 1 by norm_num) hx))
    (sub_le_self _ (by positivity)) hn
  rw [pow_mul] at hd
  have he := hd.trans (pow_le_pow_left₀
    (pow_nonneg (sub_nonneg.mpr (div_le_self zero_le_one hx)) _) hz _)
  unfold loss
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ) ≤ 2^h)) (by positivity : (0:ℝ) ≤ (2^g * 2^b)^(2^h))).trans ?_
  change _ * _ * (2^g * 2^b)^m ≤ ((1/2:ℝ)^k)^m
  rw [pow_add,pow_mul]
  simp only [pow_add,mul_pow,div_pow,one_pow]
  field_simp
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.NativeCube
