import FormalProof4FHE.LWE.GSWOneCircularPairedSecurityFamily
import FormalProof4FHE.LWE.GSWOneCircularNativeSpanRank

/-! # Controlling the bias of a secret-dependent hash test -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedAverage

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open LeftoverHash (binarySubsetSum)
open NativeHints (deviation)
open NativeSpan (applyRow mass weighted matrix_kernel)
open BoundedMoment
open NativeBias (iid_average uniform_average)

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Seed" => Fin n → G
local notation "Profile" => Bits n → (Fin n → G) → G → ℝ
local notation "g" => (Fintype.card G:ℝ)
local notation "half" k:arg => (1 / 2 : ℝ)^k

/-! ## How variation under a uniform hash bounds the energy of the comparison -/

open PlantedMasks (delta blend pair_mean blend_energy)
open NativeHints (mark lift prepend lift_prepend prepend_injective deviation_eq)

/-- The squared error of all binary selections is controlled by the actual
mean square of the test. The test may have arbitrary real values. -/
theorem energy (x : K) (F : (Seed) → ℝ) :
    ∑ y, (delta x y F)^2 ≤ g * 𝔼 C, (F C)^2 := by
  let a := fun y ↦ delta x y F
  have h : (𝔼 C, 2 * g * (blend x a C * F C)) ≤
      𝔼 C, ((blend x a C)^2 + g^2 * (F C)^2) := by
    refine Finset.expect_le_expect fun C _ ↦ ?_
    nlinarith only [sq_nonneg (blend x a C - g * F C)]
  rw [← Finset.mul_expect,pair_mean,Finset.expect_add_distrib,← Finset.mul_expect] at h
  have he := blend_energy (G := G) x a
  change (∑ y, (a y)^2) ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < g)
  rw [show (∑ t, a t * delta x t F) = ∑ t, (a t)^2 by simp only [a,sq]] at h
  linarith only [h,he]

theorem selection (F : (Seed) → G → ℝ) :
    ∑ s : K, (deviation s F)^2 ≤ g * 𝔼 T, 𝔼 z, (F T z)^2 := by
  simp_rw [deviation_eq]
  let h := fun y ↦ (delta (mark n) y (lift F))^2
  have hm := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (prepend (n := n) false))) (f := h)
    (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image (prepend_injective _).injOn] at hm
  refine hm.trans ((energy _ _).trans_eq ?_)
  rw [NativeHints.separate (fun C ↦ (lift F C)^2)]
  simp only [lift_prepend]

noncomputable def center (F : (Seed) → G → ℝ) (T : Seed) (w : G) :=
  F T w - 𝔼 v, F T v

theorem center_eq (s : K) (F : (Seed) → G → ℝ) :
    deviation s (center F) = deviation s F := by
  simp only [deviation,center,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,sub_self,sub_zero]

noncomputable def variation (J : Profile) : ℝ :=
  𝔼 s, 𝔼 T, 𝔼 w, (center (J s) T w)^2

noncomputable def change (J : Profile) : Matrix K K ℝ :=
  Matrix.of fun t s ↦ deviation t (J s)

theorem change_energy (J : Profile) :
    mass (change J) ≤ (2:ℝ)^n * g * variation J := by
  change (∑ t, ∑ s, change J t s ^ 2) ≤ _
  rw [Finset.sum_comm]
  have h (s : K) (_ : s ∈ Finset.univ) :
      (∑ t, change J t s ^ 2) ≤ g * 𝔼 T, 𝔼 z, (center (J s) T z)^2 := by
    simpa only [center_eq,change,Matrix.of_apply] using selection (center (J s))
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [← Finset.mul_sum,variation,Fintype.expect_eq_sum_div_card]
  rw [show (Fintype.card (Bits n):ℝ) = 2^n by simp [Bits]]
  field_simp

/-! ## Projecting the centered comparison onto its row space -/

noncomputable def linked (J : Profile) :=
  𝔼 s, 𝔼 T, J s T (binarySubsetSum T s)

noncomputable def baseline (J : Profile) :=
  𝔼 s, 𝔼 T, 𝔼 w, J s T w

noncomputable def separateKey (J : Profile) :=
  𝔼 s, 𝔼 t : K, 𝔼 T, J s T (binarySubsetSum T t)

/-- Rank is charged only after centering and averaging. Variation uses
a uniform independent vector, without the planted equality. -/
noncomputable def charge (J : Profile) : ℝ := (change J).rank * variation J

theorem estimate (J : Profile) :
    (linked J - baseline J)^2 ≤ charge J * g / 2^n := by
  obtain ⟨R,hr,he⟩ := matrix_kernel (change J)
  have h : linked J - baseline J = 𝔼 s, applyRow R s (change J s) := by
    rw [linked,baseline,← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun s _ ↦ he s s
  rw [h,Fintype.expect_eq_sum_div_card,div_pow]
  rw [show (Fintype.card (Bits n):ℝ) = 2^n by simp [Bits]]
  refine (div_le_div_of_nonneg_right ((weighted R (change J)).trans
    (mul_le_mul_of_nonneg_left (change_energy J)
      (by rw [hr]; positivity))) (by positivity)).trans_eq ?_
  rw [hr,charge]
  field_simp

def Light (k : ℕ) (J : Profile) := charge J * g * 2^(2*k) ≤ 2^n

theorem light {k : ℕ} (J : Profile) (h : Light k J) :
    |linked J - baseline J| ≤ half k := by
  refine le_of_sq_le_sq ?_ (by positivity : 0 ≤ half k)
  rw [sq_abs]
  refine (estimate J).trans ?_
  rw [div_pow,div_pow,one_pow,one_pow,← pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm k 2]
  exact h

theorem independent (k : ℕ) (J : Profile) (h : ∀ s T w, |J s T w| ≤ 1)
    (hc : Fintype.card G * 2^(2*k) ≤ 2^n) :
    |separateKey J - baseline J| ≤ half k := by
  refine uniform_average _ _ fun s ↦ ?_
  have hu := PairedCompression.extract k (fun _ : K ↦ ()) (G := G)
    (by simpa only [Fintype.card_unit,one_mul] using hc)
    (fun _ ↦ J s) (fun _ ↦ h s)
  simpa only [Finset.expect_const Finset.univ_nonempty] using hu

/-! ## An exact short description is sufficient -/

theorem variation_unit (J : Profile) (h : ∀ s T w, |J s T w| ≤ 1) :
    variation J ≤ 1 := by
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦
    Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_
  refine le_trans (b := 𝔼 w, (J s T w - 0)^2) ?_ ?_
  · rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (NativeSpan.shift_energy (J s T) 0) (by positivity)
  refine Finset.expect_le Finset.univ_nonempty fun w _ ↦ ?_
  simpa only [sub_zero,sq_abs,one_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (h s T w) 2

theorem light_of_rank {k r : ℕ} (J : Profile) (h : ∀ s T w, |J s T w| ≤ 1)
    (hr : (change J).rank ≤ r) (hc : r * Fintype.card G * 2^(2*k) ≤ 2^n) :
    Light k J := by
  have hh : charge J ≤ r :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (variation_unit J h)).trans (Nat.cast_le.mpr hr)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)) (by positivity : 0 ≤ (2:ℝ)^(2*k))).trans ?_
  exact_mod_cast hc

theorem rank_of_labels {L : Type} [Fintype L] (J : Profile) (z : K → L)
    (he : ∀ s t, z s = z t → center (J s) = center (J t)) :
    (change J).rank ≤ Fintype.card L := by
  let B : Matrix K L ℝ := Matrix.of fun i l ↦ deviation i (center (J (Function.invFun z l)))
  have h : change J = B.submatrix id z := by
    ext i t
    change deviation i (J t) = deviation i (center (J (Function.invFun z (z t))))
    rw [he _ t (Function.invFun_eq ⟨t,rfl⟩),center_eq]
  rw [h]
  exact (Matrix.rank_submatrix_le B id z).trans (Matrix.rank_le_card_width B)

/-! ## Averages and one-sided bounds over uniform independent inputs -/

theorem weighted_unit {I : Type} [Fintype I] (μ : ProbComp I)
    (f : I → ℝ) {b : ℝ} (h : ∀ i, |f i| ≤ b) :
    |expectation μ f| ≤ b := by
  simpa only [expectation_const,sub_zero] using iid_average μ f (fun _ ↦ 0) (D := b)
    (fun i _ ↦ by simpa only [sub_zero] using h i)

theorem mean_unit {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ)
    {b : ℝ} (h : ∀ i, |f i| ≤ b) :
    |𝔼 i, f i| ≤ b :=
  (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ h i)

/-- The upper and lower functions can themselves be averages. This lets
their row spaces vary with hidden randomness, such as the binary factor. -/
def Controlled (k : ℕ) (J : Profile) := ∃ (I : Type) (_ : Fintype I)
    (μ : ProbComp I) (F : I → (Profile)), (∀ i, Light k (F i)) ∧
    ∀ s T w, J s T w = expectation μ (fun i ↦ F i s T w)

def Sandwich (k : ℕ) (ε : ℝ) (J : Profile) :=
  ∃ L U : Profile, Controlled k L ∧ Controlled k U ∧
    (∀ s T w, L s T w ≤ J s T w ∧ J s T w ≤ U s T w) ∧
    baseline U - baseline L ≤ ε

theorem controlled_of_light {k : ℕ} {J : Profile} (h : Light k J) : Controlled k J :=
  ⟨Unit,inferInstance,pure (),fun _ ↦ J,fun _ ↦ h,fun _ _ _ ↦ (expectation_const _ _).symm⟩

theorem of_controlled {k : ℕ} {J : Profile} (h : Controlled k J) :
    Sandwich k 0 J :=
  ⟨J,J,h,h,fun _ _ _ ↦ ⟨le_rfl,le_rfl⟩,(sub_self _).le⟩

theorem swap {I B : Type} [Fintype I] [Fintype B] (μ : ProbComp I) (P : I → B → ℝ) :
    (𝔼 b, expectation μ (fun i ↦ P i b)) = expectation μ (fun i ↦ 𝔼 b, P i b) := by
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]

theorem controlled {k : ℕ} {J : Profile} (h : Controlled k J) :
    |linked J - baseline J| ≤ half k := by
  obtain ⟨I,inst,μ,F,hf,he⟩ := h
  simp only [linked,baseline,he,swap]
  exact iid_average μ _ _ (fun i _ ↦ light _ (hf i))

theorem sandwich {k : ℕ} {ε : ℝ} {J : Profile} (h : Sandwich k ε J) :
    |linked J - baseline J| ≤ half k + ε := by
  obtain ⟨L,U,hl,hu,he,hε⟩ := h
  have h₁ : linked L ≤ linked J :=
    Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun T _ ↦ (he s T _).1
  have h₂ : linked J ≤ linked U :=
    Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun T _ ↦ (he s T _).2
  have h₃ : baseline L ≤ baseline J :=
    Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun T _ ↦
      Finset.expect_le_expect fun w _ ↦ (he s T w).1
  have h₄ : baseline J ≤ baseline U :=
    Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun T _ ↦
      Finset.expect_le_expect fun w _ ↦ (he s T w).2
  rw [abs_le]
  constructor
  · linarith only [h₁,h₄,hε,(abs_le.mp (controlled hl)).1]
  linarith only [h₂,h₃,hε,(abs_le.mp (controlled hu)).2]

end FormalProof4FHE.LWE.GSWOneCircular.PairedAverage
