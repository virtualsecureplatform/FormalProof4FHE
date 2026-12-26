import FormalProof4FHE.LWE.GSWOneCircularStoredParityKernelGates

/-! # Uniform masks and conditional binary solutions of one homogeneous equation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Fibers
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k

open Digits.Carry (block pos hint)
local notation "W" => block k
local notation "T" => ZMod (2^k)
local notation "U" => Fin N → T

open Digits.Kernel (pack spike code)
local notation "m" => (2:ℝ)^k

noncomputable def density (s : Secret k) (A : AType) : ℝ := if s = Swap.fallback k then 0 else if code k s A = 0 then m else 0

noncomputable def dev (s : Secret k) (A : AType) := density k s A - 1

theorem unchanged (t : Secret k) {i : Fin N} (hi : t i = false) (A : AType) (b : T) :
    code k t (A + spike k i (pack k b)) = code k t A := by
  rw [Kernel.raised,Kernel.code,Coefficients.high_shift,Coefficients.value,dotProduct_add]
  have he : (binaryEmbed t ⬝ᵥ Pi.single i b : T) = 0 := by
    simp [dotProduct,binaryEmbed,Pi.single_apply,hi]
  rw [he,add_zero]
  rfl

theorem cancel (s t : Secret k) {i : Fin N} (hs : s i = true) (ht : t i = false) :
    (𝔼 A, dev k s A * dev k t A) = 0 := by
  have h (b : T) : (𝔼 A, dev k s (A + spike k i (pack k b)) * dev k t A) =
      𝔼 A, dev k s A * dev k t A := by
    refine Fintype.expect_equiv (Equiv.addRight (spike k i (pack k b))) _ _ fun A ↦ ?_
    simp only [Equiv.coe_addRight,dev,density,unchanged k t ht]
    rfl
  have hz (A : AType) : (𝔼 b, dev k s (A + spike k i (pack k b))) = 0 := by
    have hne : s ≠ Swap.fallback k := by
      intro hse; subst s; simp [Swap.fallback] at hs
    simp only [dev,density,hne,ite_false,Kernel.move k s hs,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty]
    rw [Fintype.expect_eq_sum_div_card,Finset.sum_eq_single (-code k s A)]
    · simp [show (2:ℝ)^k ≠ 0 by positivity]
    · intro b _ hb
      rw [ite_eq_right (show code k s A + b ≠ 0 by
        intro he; exact hb (eq_neg_of_add_eq_zero_right he))]
    · simp
  calc
    _ = 𝔼 b, 𝔼 A, dev k s (A + spike k i (pack k b)) * dev k t A := by
      simp only [h,Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      simp only [← Finset.expect_mul,hz,zero_mul,Finset.expect_const Finset.univ_nonempty]

theorem orthogonal (s t : Secret k) (hne : s ≠ t) :
    (𝔼 A, dev k s A * dev k t A) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  · simp_rw [mul_comm (dev k s _)]
    exact cancel k t s ht hs
  exact cancel k s t hs ht

theorem small (s : Secret k) (A : AType) : dev k s A ^ 2 ≤ m^2 := by
  have hm : 1 ≤ m := one_le_pow₀ (by norm_num)
  unfold dev density
  split_ifs <;> nlinarith

theorem moment :
    (𝔼 A, (𝔼 s, dev k s A)^2) ≤ m^2 / (2:ℝ)^N := by
  simp only [sq,Finset.expect_mul,Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [Finset.expect_comm,Fintype.expect_eq_sum_div_card,Finset.sum_eq_single s]
  · have h : (Fintype.card (Secret k) : ℝ) = (2:ℝ)^N := by simp [Secret,Prediction.Bits]
    rw [h]
    exact div_le_div_of_nonneg_right (Finset.expect_le Finset.univ_nonempty fun A _ ↦
      by simpa only [sq] using small k s A) (by positivity)
  · exact fun t _ ht ↦ orthogonal k t s ht
  · simp

theorem slack : m^2 / (2:ℝ)^N ≤ ((1/2:ℝ)^k)^2 := by
  have hd : (k+k)+(k+k) ≤ N := by
    unfold dimension RecursiveFeatureBootstrapParameters.dimension
      RecursiveFeaturePublicKeyParameters.dimension binaryDimension scale
    have h := Nat.pow_le_pow_right (show 0 < k+1 by omega) (show 2 ≤ 5 by decide)
    nlinarith
  rw [one_div,inv_pow,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,sq,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hd

theorem deviation : (𝔼 A, |𝔼 s, dev k s A|) ≤ (1/2:ℝ)^k := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (Tangent.mean_square _).trans ?_
  simp only [sq_abs]
  exact (moment k).trans (slack k)

def solutions (A : AType) :=
  Finset.univ.filter fun s : Secret k ↦ s ≠ Swap.fallback k ∧ code k s A = 0

variable (G : Secret k → Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k)) → ℝ)

noncomputable def above (A : AType) := 𝔼 s ∈ solutions k A, G s A

theorem sum (A : AType) (g : Secret k → ℝ) :
    (∑ s, density k s A * g s) = m * ∑ s ∈ solutions k A, g s := by
  rw [solutions,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s = Swap.fallback k
  · simp [hs,density]
  by_cases hc : code k s A = 0 <;> simp [density,hc,hs]

theorem identity (A : AType) :
    (𝔼 s, density k s A * G s A) - above k G A =
      (𝔼 s, dev k s A) * above k G A := by
  have h : (solutions k A).card * above k G A = ∑ s ∈ solutions k A, G s A := by
    by_cases he : solutions k A = ∅
    · simp [he]
    have hp : (0 : ℝ) < (solutions k A).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
    rw [above,Finset.expect_eq_sum_div_card,mul_div_cancel₀ _ hp.ne']
  have hc := sum k A (fun _ ↦ (1:ℝ))
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at hc
  simp only [dev,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,sum,hc,← h]
  ring

noncomputable def weighted := 𝔼 s, 𝔼 A, density k s A * G s A
noncomputable def conditioned := 𝔼 A, above k G A

theorem comparison (hg : ∀ s A, G s A ∈ Set.Icc (0:ℝ) 1) :
    |weighted k G - conditioned k G| ≤ (1/2:ℝ)^k := by
  rw [weighted,conditioned,Finset.expect_comm,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (deviation k))
  refine Finset.expect_le_expect fun A _ ↦ ?_
  rw [identity,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_of_nonneg (show 0 ≤ above k G A from Finset.expect_nonneg fun s _ ↦ (hg s A).1)]
  rcases (solutions k A).eq_empty_or_nonempty with h|h
  · simp [above,h]
  exact Finset.expect_le h fun s _ ↦ (hg s A).2

noncomputable def planted := 𝔼 s, 𝔼 A, G s (Homogeneous.project k s A)

theorem reweight (s : Secret k) (hs : s ≠ Swap.fallback k) :
    (𝔼 A, density k s A * G s A) = 𝔼 A, G s (Homogeneous.project k s A) := by
  cases h : Homogeneous.pick k s with
  | none =>
    exfalso
    apply hs
    funext i
    change s i = false
    by_contra! hi
    have ht : ∃ i, s i = true := ⟨i,by simpa using hi⟩
    simp [Homogeneous.pick,ht] at h
  | some i =>
    have he (A : AType) : density k s A * G s A =
        m * (if code k s A = 0 then G s A else 0) := by
      by_cases ha : code k s A = 0 <;> simp [density,hs,ha]
    simp_rw [he]
    rw [← Finset.mul_expect,Kernel.uniform k s (Homogeneous.chosen k s h),
      mul_div_cancel₀ _ (by positivity : m ≠ 0)]
    simp only [Homogeneous.project,h]

theorem rare (hg : ∀ s A, G s A ∈ Set.Icc (0:ℝ) 1) :
    |planted k G - weighted k G| ≤ (1/2:ℝ)^N := by
  rw [planted,weighted,← Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card,
    Finset.sum_eq_single (Swap.fallback k)]
  · simp only [density,ite_true,zero_mul,Finset.expect_const Finset.univ_nonempty,sub_zero]
    rw [abs_div,abs_of_nonneg (show 0 ≤ (Fintype.card (Secret k):ℝ) from Nat.cast_nonneg _)]
    have hc : (Fintype.card (Secret k) : ℝ) = (2:ℝ)^N := by simp [Secret,Prediction.Bits]
    rw [hc,one_div,inv_pow,← one_div]
    exact div_le_div_of_nonneg_right ((Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun A _ ↦ by
        rw [abs_of_nonneg (hg _ _).1]; exact (hg _ _).2)) (by positivity)
  · intro s _ hs; rw [reweight k G s hs,sub_self]
  · simp

theorem distance (hg : ∀ s A, G s A ∈ Set.Icc (0:ℝ) 1) :
    |planted k G - conditioned k G| ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  have hd : k ≤ N := by
    unfold dimension RecursiveFeatureBootstrapParameters.dimension
      RecursiveFeaturePublicKeyParameters.dimension binaryDimension scale
    have h : k+1 ≤ (k+1)^5 := Nat.le_self_pow (by decide) _
    omega
  exact (abs_sub_le _ (weighted k G) _).trans (add_le_add
    ((rare k G hg).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd))
    (comparison k G hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Fibers
