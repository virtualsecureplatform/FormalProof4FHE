import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothTail

/-! # A collision bound for the translated subset sum distribution -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto
variable {q m n : ℕ} [NeZero m]
local notation "R" => ZMod q
local notation "U" => Prediction.Bits n
local notation "Tape" => Fin n → Fin m × Fin m
local notation "Dice" => Fin m × Fin m

variable {Y : Type} [AddCommGroup Y] [Fintype Y]
local notation "K" => (Fintype.card Y : ℝ)
local notation "Rows" => Fin n → Y
local notation "Coins" => (Fin n → Y) × (Fin n → Fin m × Fin m)

noncomputable def point {X : Type} (u v : X) : ℝ := if u = v then 1 else 0

noncomputable def changeAt {X : Type} [Add X] (v u y : X) := point u y - point (u+v) y

omit [NeZero m] in
theorem cross_sum (x y v : Y) :
    (∑ z, changeAt v x z * changeAt v y z) =
      2 * point (x-y) 0 - point (x-y) v - point (x-y) (-v) := by
  have hp (a b : Y) : (∑ z, point a z * point b z) = point a b := by
    simp [point]
  simp only [changeAt,sub_mul,mul_sub,Finset.sum_sub_distrib,hp]
  have he : x + v = y ↔ x - y = -v := by rw [sub_eq_iff_eq_add,neg_add_eq_sub,eq_sub_iff_add_eq]
  simp only [point,add_left_inj,sub_eq_zero,he,show x - y = v ↔ x = y + v from
    by rw [sub_eq_iff_eq_add,add_comm v]]
  ring

variable [NeZero q]

noncomputable def cross (e : U → R) (v : Y × R) (s t : U) (w : Coins) :=
  ∑ z, changeAt v (sample e w s) z * changeAt v (sample e w t) z

theorem cross_bound (hm : m ≤ q) (e : U → R) (b : Y) (z : ℤ) (s t : U) :
    (𝔼 w : Coins, cross e (b,(z:R)) s t w) ≤
      (if s = t then (2:ℝ) else 0) + 2 * (1/K) * ((z.natAbs:ℝ) / (m:ℝ)^2) := by
  by_cases h : s = t
  · rw [ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity :
      0 ≤ 2 * (1/K) * ((z.natAbs:ℝ) / (m:ℝ)^2)))
    apply Finset.expect_le Finset.univ_nonempty
    intro w _
    rw [cross,cross_sum]
    unfold point
    split_ifs <;> norm_num
  rw [ite_eq_right h,zero_add]
  have he (v : Y × R) : (𝔼 w : Coins, point (sample e w s - sample e w t) v) =
      (1/K) * matchAt m e s t v.2 := by
    rw [← product_law e s t h v]
    apply Finset.expect_congr rfl
    intro w _
    unfold point
    split <;> simp_all only
  simp only [cross,cross_sum,Finset.expect_sub_distrib,← Finset.mul_expect,
    he,Prod.snd_zero,Prod.snd_neg]
  have h1 := (abs_le.mp (match_shift hm e s t h z)).1
  have h2 := (abs_le.mp (match_shift hm e s t h (-z))).1
  rw [Int.cast_neg,Int.natAbs_neg] at h2
  have hn : 0 ≤ 1/K := by positivity
  linarith only [mul_le_mul_of_nonneg_left h1 hn,mul_le_mul_of_nonneg_left h2 hn]

noncomputable def imbalance (e : U → R) (v : Y × R) (w : Coins) (x : Y × R) :=
  𝔼 s : U, changeAt v (sample e w s) x

omit [NeZero m] in
theorem energy_eq (e : U → R) (v : Y × R) :
    (𝔼 w : Coins, ∑ x, imbalance e v w x ^ 2) =
      𝔼 s : U, 𝔼 t : U, 𝔼 w : Coins, cross e v s t w := by
  have he (w : Coins) : (∑ x, imbalance e v w x ^ 2) = 𝔼 s, 𝔼 t, cross e v s t w := by
    simp only [cross,Finset.expect_sum_comm,← Finset.mul_expect,← Finset.expect_mul,
      imbalance,sq]
  simp_rw [he]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm]

theorem energy_bound (hm : m ≤ q) (e : U → R) (b : Y) (z : ℤ) :
    (𝔼 w : Coins, ∑ x, imbalance e (b,(z:R)) w x ^ 2) ≤
      2 / (2:ℝ)^n + 2 * (1/K) * ((z.natAbs:ℝ) / (m:ℝ)^2) := by
  rw [energy_eq]
  have he (s : U) : (𝔼 t : U, if s = t then (2:ℝ) else 0) = 2 / (2:ℝ)^n := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [Prediction.Bits]
  refine (Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun t _ ↦ cross_bound hm e b z s t))).trans ?_
  simp only [Finset.expect_add_distrib,he,Finset.expect_const Finset.univ_nonempty,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
