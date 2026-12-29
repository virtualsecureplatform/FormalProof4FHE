import FormalProof4FHE.LWE.GSWOneCircularDiscVerticesSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeCubeSecurity

/-! # Low degree control of dyadic probes with side information -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CubeProbe
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction

open NativeCube (PullsBack Balanced Dual Room)
open LeftoverHash (binarySubsetSum)
open DyadicProbe (Root phase wave height read)

/-! ## Complex waves as balanced functions over power-of-two groups -/

section
open scoped Fin.CommRing

variable {k n r b t : ℕ} {ω : ℂ}
local notation "Q" => Fin (2^(r+1))
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1))
local notation "Ks" => Bits (dimension k)

theorem reduce_power (h : Root r ω) (a : ℕ) : ω^(a % 2^(r+1)) = ω^a := by
  conv => rhs; rw [← Nat.mod_add_div a (2^(r+1)),pow_add,pow_mul,h.period,one_pow,mul_one]

theorem shifted (h : Root r ω) (x : Q) : phase r ω (x + (2^r : ℕ) • 1) = -phase r ω x := by
  have he : (2^r : ℕ) • (1:Q) = Nat.cast (2^r : ℕ) := nsmul_one _
  rw [DyadicProbe.phase,he,Fin.val_add,reduce_power h,pow_add,Fin.val_natCast,reduce_power h,
    show ω^(2^r) = -1 from h,mul_neg_one,DyadicProbe.phase]

theorem balanced (h : Root r ω) (P : ℂ → ℝ) (hp : ∀ z, P (-z) = -P z) :
    Balanced r (fun x : Q ↦ P (phase r ω (-x))) := by
  intro y
  let f : Q → ℝ := fun a ↦ P (phase r ω (-(y + (2^r : ℕ) • a)))
  have he : (𝔼 a, f a) = -(𝔼 a, f a) := by
    rw [← Finset.expect_neg_distrib]
    apply Fintype.expect_equiv (Equiv.subRight (1:Q)).symm
    intro a
    change f a = -f (a + 1)
    unfold f
    rw [← hp,← shifted h]
    congr 2
    rw [smul_add]
    abel
  change (𝔼 a, f a) = 0
  linarith

theorem phase_sum (h : Root r ω) (x : Rot) (s : Ks) :
    phase r ω (binarySubsetSum x s) = wave k r ω s x := by
  have he : binarySubsetSum x s = (Nat.cast (height k r s x) : Q) := by
    rw [height,Nat.cast_sum,binarySubsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : (Nat.cast (x i).val : Q) = x i :=
      Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (x i).isLt))
    cases s i <;> simp [hv]
  rw [he,DyadicProbe.phase,Fin.val_natCast,reduce_power h,wave]

end

/-! ## Adaptive correlation at a fixed response offset -/

section

variable {k n r b t : ℕ} {ω : ℂ}
local notation "Q" => Fin (2^(r+1+1))
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1+1))
local notation "free" => Bits n

open NativeCube (moment weighted_bound dual_power moment_nonneg mean_power)
open NativeBias (sampleAt)
variable {ι : Bits n → Bits (dimension k)} (hι : PullsBack (Fin (2^(r+1+1))) ι)
    (W : Bits n → ℝ) (hw : ∀ u, |W u| ≤ 1)

include hι hw in
theorem fixed (f : Q → ℝ) (hf : Balanced (r+1) f) (hb : ∀ x, |f x| ≤ 1) :
    (𝔼 T : Rot, moment (r+1) (fun s ↦ sampleAt f T 0 (ι s) * W s)) ≤
      (2:ℝ)^(r+1+1) * NativeCube.loss n (r+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_bound hι f hf hb W hw)
    (by positivity : (0:ℝ) ≤ 2^(r+1+1)))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f := fun z ↦
    moment (r+1) (fun s ↦ sampleAt f T z (ι s) * W s))
    (fun _ _ ↦ moment_nonneg _) (Finset.mem_univ 0)

include hι hw in
theorem test_bound (f : Q → ℝ) (hf : Balanced (r+1) f) (hb : ∀ x, |f x| ≤ 1)
    (J : (Rot) → free → ℝ) (hj : ∀ T, Dual r (2^b) (J T))
    (hr : Room n (r+1) (r+1+1) b t) :
    |𝔼 T : Rot, 𝔼 s, sampleAt f T 0 (ι s) * W s * J T s| ≤ (1/2:ℝ)^t := by
  apply le_of_pow_le_pow_left₀ (show 2^(r+1) ≠ (0:ℕ) by positivity) (by positivity)
  have hh : Even (2^(r+1) : ℕ) := by rw [pow_succ,mul_two]; exact ⟨_,rfl⟩
  rw [hh.pow_abs]
  refine (mean_power _ _).trans (le_trans ?_ (NativeCube.rate hr))
  have h := fixed hι W hw f hf hb
  rw [mul_pow,mul_comm (NativeCube.loss _ _),mul_assoc]
  have he : (2:ℝ)^(r+1+1) ≤ ((2:ℝ)^(r+1+1))^(2^(r+1)) :=
    le_self_pow₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hz : 0 ≤ NativeCube.loss n (r+1) := by
    have hn := le_trans (Finset.expect_nonneg fun T _ ↦ moment_nonneg _) h
    exact nonneg_of_mul_nonneg_right hn (by positivity)
  rw [← mul_assoc, mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right he hz))
    (by positivity : (0:ℝ) ≤ (2^b)^(2^(r+1))))
  rw [Finset.expect_mul]
  exact Finset.expect_le_expect fun T _ ↦ dual_power (hj T) _

end

/-! ## Weighted dyadic probes with bounded dual norm -/

section

variable {k n r b t : ℕ} {ω : ℂ}
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1+1))

open NativeCube (moment weighted_bound dual_power moment_nonneg mean_power)
open NativeBias (sampleAt)
variable {ι : Bits n → Bits (dimension k)} (hι : PullsBack (Fin (2^(r+1+1))) ι)
    (W : Bits n → ℝ) (hw : ∀ u, |W u| ≤ 1)

variable (h : Root (r+1) ω) {J : (Fin (dimension k) → Fin (2^(r+1+1))) → Bits n → ℝ}
    (hj : ∀ T, Dual r (2^b) (J T)) (hr : Room n (r+1) (r+1+1) b t)

include h hι hw hj hr in
theorem component (P : ℂ → ℝ) (hp : ∀ z, P (-z) = -P z) (hu : ∀ z, |P z| ≤ ‖z‖) :
    |𝔼 s, 𝔼 T : Rot, P (wave k (r+1) ω (ι s) T) * (W s * J T s)| ≤ (1/2:ℝ)^t := by
  have he := test_bound hι W hw _ (balanced h P hp)
    (fun x ↦ (hu _).trans (h.norm _).le) J hj hr
  rw [Finset.expect_comm]
  simpa only [NativeBias.sampleAt,zero_sub,neg_neg,phase_sum h,mul_assoc] using he

include h hι hw hj hr in
theorem weighted :
    ‖𝔼 s, read k (r+1) ω (ι s) (fun T ↦ W s * J T s)‖ ≤
      (1/2:ℝ)^t + (1/2:ℝ)^t := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · simpa only [DyadicProbe.read,Complex.re_expect,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] using
      component hι W hw h hj hr Complex.re Complex.neg_re Complex.abs_re_le_norm
  simpa only [DyadicProbe.read,Complex.im_expect,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add] using
    component hι W hw h hj hr Complex.im Complex.neg_im Complex.abs_im_le_norm

end

/-! ## A side label chosen from the free bits -/

section

variable {k n r b t : ℕ} {ω : ℂ}
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1+1))
local notation "free" => Bits n

variable {ι : Bits n → Bits (dimension k)} (hι : PullsBack (Fin (2^(r+1+1))) ι)
    (h : Root (r+1) ω)

include hι h in
theorem labeled {I : Type} [Fintype I] {l : ℕ} (hi : Fintype.card I ≤ 2^l)
    (a : free → I) (J : I → (Rot) → free → ℝ) (hj : ∀ i T, Dual r (2^b) (J i T))
    (hr : Room n (r+1) (r+1+1) b (l+t)) :
    ‖𝔼 s, read k (r+1) ω (ι s) (fun T ↦ J (a s) T s)‖ ≤
      (1/2:ℝ)^t + (1/2:ℝ)^t := by
  let W := fun (i : I) (s : free) ↦ if a s = i then (1:ℝ) else 0
  let f := fun (i : I) (s : free) ↦ read k (r+1) ω (ι s) (fun T ↦ W i s * J i T s)
  have he (s) : read k (r+1) ω (ι s) (fun T ↦ J (a s) T s) = ∑ i, f i s := by
    rw [Fintype.sum_eq_single (a s)]
    · simp [f,W]
    intro i hn
    simp [f,W,Ne.symm hn,DyadicProbe.read]
  simp_rw [he]
  rw [Finset.expect_sum_comm]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ ↦
    weighted hι (W i) (fun s ↦ by unfold W; split <;> norm_num) h (hj i) hr) ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (Fintype.card I:ℝ) ≤ (2:ℝ)^l by exact_mod_cast hi)
    (by positivity : (0:ℝ) ≤ (1/2)^(l+t)+(1/2)^(l+t))).trans_eq ?_
  rw [pow_add,mul_add,← mul_assoc,← mul_pow]
  norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.CubeProbe
