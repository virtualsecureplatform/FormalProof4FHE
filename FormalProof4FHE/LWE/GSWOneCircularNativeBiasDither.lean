import FormalProof4FHE.LWE.GSWOneCircularNativeBiasFourth

/-! # Adaptive Walsh tests with a random representative of each coset -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBias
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

open Switch.Slice (coefficient)
open Parity (walsh flipBy)
variable {n : ℕ}
open LeftoverHash (binarySubsetSum)
variable {G : Type} [AddCommGroup G]
local notation "Rows" => Fin n → G

noncomputable def normOne (F : Bits n → ℝ) := ∑ w, |coefficient F w|

theorem multiply_spectrum (f J : Bits n → ℝ) :
    (𝔼 s, f s * J s) = ∑ w, coefficient f w * coefficient J w := by
  conv_lhs =>
    enter [2,s,2]
    rw [← Switch.Slice.inversion J s]
  simp only [Finset.mul_sum,Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  conv_rhs => rw [coefficient,Finset.expect_mul]
  exact Finset.expect_congr rfl fun _ _ ↦ by ring

theorem test_fourth (f J : Bits n → ℝ) {B : ℝ} (h : normOne J ≤ B) :
    (𝔼 s, f s * J s)^4 ≤ (∑ w, (coefficient f w)^4) * B^4 := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun w ↦ |coefficient f w|) Finset.univ_nonempty
  have hb : |𝔼 s, f s * J s| ≤ |coefficient f z| * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    rw [multiply_spectrum,normOne,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hz w hw) (abs_nonneg _)
  have hp := pow_le_pow_left₀ (abs_nonneg _) hb 4
  rw [mul_pow,Even.pow_abs (by decide : Even 4),Even.pow_abs (by decide : Even 4)] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun w ↦ (coefficient f w)^4) (fun _ _ ↦ by positivity) (Finset.mem_univ z))
    (by positivity))

theorem fourth_mean {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x)^4 ≤ 𝔼 x, (f x)^4 := by
  simp only [show 4 = 2*2 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (square_mean Finset.univ_nonempty f) 2).trans
    (square_mean Finset.univ_nonempty _)

variable [Fintype G]

theorem adaptive (f : G → ℝ) (hf : Balanced f) (hb : ∀ x, |f x| ≤ 1)
    (W : Bits n → ℝ) (hw : ∀ s, |W s| ≤ 1)
    (J : (Rows) → G → Bits n → ℝ) {B : ℝ} (h : ∀ T z, normOne (J T z) ≤ B) :
    (𝔼 T, 𝔼 z, 𝔼 s, sampleAt f T z s * W s * J T z s)^4 ≤ 3 * (3/4:ℝ)^n * B^4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (moment (n := n) f hf hb W hw) (by positivity))
  simp only [Finset.expect_mul]
  refine (fourth_mean _).trans (Finset.expect_le_expect fun T _ ↦ ?_)
  exact (fourth_mean _).trans (Finset.expect_le_expect fun z _ ↦ test_fourth _ _ (h T z))

/-! ## Offsets that make each coset of twice the image group unbiased -/

section
local notation "K" => (Fintype.card G : ℝ)

def Representative (D : G → G) := ∀ r, ∃ h, r = D r + (h+h)

noncomputable def deviation (D : G → G) (x : G) : ℝ :=
  (𝔼 r, if x = D r then (1:ℝ) else 0) - 1/K

theorem deviation_bound (D : G → G) (x : G) : |deviation D x| ≤ 1 := by
  have hb : 1/K ≤ 1 := div_le_self zero_le_one (by exact_mod_cast Fintype.card_pos (α := G))
  have hc : 0 ≤ 1/K := by positivity
  unfold deviation
  have ha : (𝔼 r, if x = D r then (1:ℝ) else 0) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun r _ ↦ by split <;> norm_num
  have hd : 0 ≤ 𝔼 r, if x = D r then (1:ℝ) else 0 :=
    Finset.expect_nonneg fun r _ ↦ by split <;> norm_num
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem deviation_balanced (D : G → G) (hD : Representative D) : Balanced (deviation D) := by
  intro x
  simp only [deviation,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [sub_eq_zero,Finset.expect_comm]
  calc
    _ = 𝔼 r : G, 𝔼 a : G, if x + (a+a) = r then (1:ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro r _
      obtain ⟨h,hh⟩ := hD r
      apply Fintype.expect_equiv (Equiv.addRight h)
      intro a
      rw [Equiv.coe_addRight,show x+(a+h+(a+h)) = x+(a+a)+(h+h) by abel]
      congr 1
      exact propext ⟨fun he ↦ by rw [he,← hh],fun he ↦ add_right_cancel (he.trans hh)⟩
    _ = _ := by
      rw [Finset.expect_comm]
      simp

theorem integrate (D : G → G) (x : G) (f : G → ℝ) :
    K * (𝔼 z, deviation D (z - x) * f z) = (𝔼 r, f (x + D r)) - 𝔼 z, f z := by
  have hk : K ≠ 0 := by positivity
  have h (r : G) : K * (𝔼 z, (if z - x = D r then (1:ℝ) else 0) * f z) =
      f (x + D r) := by
    simp only [Fintype.expect_eq_sum_div_card,sub_eq_iff_eq_add',ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    field_simp
  simp only [deviation,sub_mul,Finset.expect_sub_distrib,Finset.expect_mul]
  rw [Finset.expect_comm,mul_sub,Finset.mul_expect]
  simp_rw [h]
  rw [← Finset.mul_expect]
  field_simp

theorem offset_comparison (D : G → G) (hD : Representative D)
    (W : Bits n → ℝ) (hw : ∀ s, |W s| ≤ 1)
    (J : (Rows) → G → Bits n → ℝ) {B : ℝ} (h : ∀ T z, normOne (J T z) ≤ B) :
    ((𝔼 T, 𝔼 s, 𝔼 r, W s * J T (binarySubsetSum T s + D r) s) - 𝔼 T, 𝔼 s, 𝔼 z, W s * J T z s)^4 ≤
      3 * (3/4:ℝ)^n * (K * B)^4 := by
  have he (T : Rows) :
      K * (𝔼 z, 𝔼 s, sampleAt (deviation D) T z s * W s * J T z s) =
      (𝔼 s, 𝔼 r, W s * J T (binarySubsetSum T s + D r) s) - 𝔼 s, 𝔼 z, W s * J T z s := by
    rw [Finset.expect_comm,Finset.mul_expect,← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro s _
    simp only [sampleAt,mul_assoc]
    exact integrate D _ (fun z ↦ W s * J T z s)
  rw [← Finset.expect_sub_distrib]
  simp_rw [← he,← Finset.mul_expect]
  rw [mul_pow,mul_pow]
  convert mul_le_mul_of_nonneg_left
    (adaptive _ (deviation_balanced D hD) (deviation_bound D) W hw J h)
    (show 0 ≤ K^4 by positivity) using 1
  ring

noncomputable def correlated (D : G → G) (J : (Rows) → G → Bits n → ℝ) (s : Bits n) :=
  𝔼 T, 𝔼 r, J T (binarySubsetSum T s + D r) s

noncomputable def independentMean (J : (Rows) → G → Bits n → ℝ) (s : Bits n) :=
  𝔼 T, 𝔼 z, J T z s

theorem absolute_comparison (D : G → G) (hD : Representative D)
    (J : (Rows) → G → Bits n → ℝ) {B : ℝ} (h : ∀ T z, normOne (J T z) ≤ B) :
    (𝔼 s, |correlated D J s - independentMean J s|)^4 ≤
      3 * (3/4:ℝ)^n * (K * B)^4 := by
  let W := fun s ↦ if correlated D J s - independentMean J s < 0 then (-1:ℝ) else 1
  have hw (s) : |W s| ≤ 1 := by unfold W; split <;> norm_num
  refine le_trans ?_ (offset_comparison D hD W hw J h)
  rw [Finset.expect_comm,Finset.expect_comm
    (f := fun T s ↦ 𝔼 z, W s * J T z s),← Finset.expect_sub_distrib]
  refine le_of_eq ?_
  congr 1
  apply Finset.expect_congr rfl
  intro s _
  simp only [← Finset.mul_expect,← mul_sub]
  change |correlated D J s - independentMean J s| =
    W s * (correlated D J s - independentMean J s)
  unfold W
  split
  next ha => rw [abs_of_neg ha, neg_one_mul]
  next ha => rw [abs_of_nonneg (le_of_not_gt ha),one_mul]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
