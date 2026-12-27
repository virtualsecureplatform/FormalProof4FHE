import FormalProof4FHE.LWE.GSWOneCircularProductColumnsSecurity
import FormalProof4FHE.LWE.GSWOneCircularAdditiveColumnsEnergy

/-! # Sum of squared deviations for fresh samples on selected columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnEnergy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open NativeHints (penalty)
open Sketch.Rectangle (mix rawResponse)
open SpareColumns (Limited Plan Valid piece pieces report reject)
open ProjectedEvents (bill)
open FreeColumns (trial low middle)
open SpareEvents (changeAt costAt slack)
open Sketch (fill)
open AdditiveColumns (energy atShift)

/-! ## Energy of a partial response test -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "SetC" => Finset (Fin (count k))
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "space" t:arg => Fin t → ZMod (modulus k)
local notation "fund" t:arg => 2 * ((2 : ℝ)^scale k)^t

noncomputable def readAt (I : SetC) (F : Raw) (A : Mask) (v : Y) :=
  𝔼 x : Y, rawResponse F A (mix I x v)

theorem trial_eq (I : SetC) (s : Ks) (v : Y) (F : Raw) :
    trial k I s v F = atShift (fresh k) (readAt k I F) s v := by
  rw [trial,expectation,atShift]
  simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod,
    Sketch.Noisy.mass,Sketch.Rectangle.observe,readAt,add_assoc]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_expect]

theorem oscillation (hk : 1 ≤ k) (I : SetC) (F : Raw) (V : phaseOf) :
    (∑ s, (trial k I s (V s) F - trial k I s 0 F)^2) ≤
      (fund I.card) * energy (readAt k I F) := by
  let e : ↥I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  let L : Y →+ (space I.card) :=
    ⟨⟨fun y i ↦ y (e.symm i).val,rfl⟩,fun _ _ ↦ rfl⟩
  let f : Mask → (space I.card) → ℝ := fun A z ↦
    𝔼 x : Y, rawResponse F A (fill I x (fun i ↦ z (e i)))
  have he : (fun A y ↦ f A (L y)) = readAt k I F := by
    funext A y
    simp only [f,L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Equiv.symm_apply_apply]
    rfl
  have ht := AdditiveColumns.finite (fresh k) ⟨width k,by unfold modulus width; rfl⟩ L
    (UniformInterval.sample_total _ _ _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      (n := scale k)) (Sketch.Noisy.fresh_point k hk) f V
  rw [he] at ht
  simp only [trial_eq]
  exact ht

theorem uniform_mix (I : SetC) (g : (Y) → ℝ) :
    (𝔼 y : Y, 𝔼 x : Y, g (mix I x y)) = 𝔼 z, g z := by
  let e := Function.Involutive.toPerm _ (FreeColumns.inverse k I)
  have he := Fintype.expect_equiv e (fun z ↦ g (mix I z.2 z.1)) (fun z ↦ g z.2) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

theorem total (I : SetC) (F : Raw) : energy (readAt k I F) ≤ idealScore F := by
  have h (A : Mask) (v : Y) : readAt k I F A v ^ 2 ≤ readAt k I F A v := by
    have h₁ : 0 ≤ readAt k I F A v :=
      Finset.expect_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have h₂ : readAt k I F A v ≤ 1 := by
      apply Finset.expect_le Finset.univ_nonempty
      intro x _
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
    nlinarith
  rw [UniformCover.average,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le_expect
  intro A _
  exact (Finset.expect_le_expect fun v _ ↦ h A v).trans_eq (uniform_mix k I (rawResponse F A))

end

/-! ## Simultaneous bounds for any phase chosen at each secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "SetC" => Finset (Fin (count k))
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "sets" d:arg => Limited (count k) d

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "fund" t:arg => 2 * ((2 : ℝ)^scale k)^t

theorem mean_square {S T : Type} [Fintype S] [Fintype T] [Nonempty T]
    (f : S → T → ℝ) {b : ℝ} (h : ∀ t, (∑ s, f s t ^ 2) ≤ b) :
    (∑ s, (𝔼 t, f s t)^2) ≤ b := by
  refine (Finset.sum_le_sum fun s _ ↦ HelperEntropy.square_mean Finset.univ_nonempty (f s)).trans ?_
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun t _ ↦ h t

theorem recenter {S T : Type} [Fintype S] [Fintype T] [Nonempty T]
    (f : S → T → ℝ) (w : S → ℝ) {b : ℝ}
    (h : ∀ v : S → T, (∑ s, (f s (v s) - w s)^2) ≤ b) (v : S → T) :
    (∑ s, (f s (v s) - 𝔼 t, f s t)^2) ≤ 4*b := by
  have he (s : S) : f s (v s) - 𝔼 t, f s t = 𝔼 t, (f s (v s) - f s t) := by
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  simp_rw [he]
  apply mean_square
  intro t
  refine (Finset.sum_le_sum (g := fun s ↦
    2*((f s (v s)-w s)^2 + (f s t-w s)^2)) (fun s _ ↦ ?_)).trans ?_
  · nlinarith [sq_nonneg (f s (v s)+f s t-2*w s)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have ht := h (fun _ ↦ t)
  linarith only [h v,ht]

theorem centered (hk : 1 ≤ k) (I : SetC) (F : Raw) (V : phaseOf) :
    (∑ s, (trial k I s (V s) F - idealScore F)^2) ≤
      4 * ((fund I.card) * idealScore F) := by
  have ht := recenter (fun s v ↦ trial k I s v F) (fun s ↦ trial k I s 0 F)
    (fun Z ↦ (oscillation k hk I F Z).trans
      (mul_le_mul_of_nonneg_left (total k I F) (by positivity))) V
  simpa only [middle] using ht

theorem retained_bound (hk : 1 ≤ k) (I : sets d) (F : Raw) (V : phaseOf) :
    (∑ s, changeAt k I.val s (V s) F ^ 2) ≤
      8 * ((2:ℝ)^scale k)^d * idealScore F := by
  have he (s : Ks) : changeAt k I.val s (V s) F ^ 2 =
      (𝔼 u, (trial k I.val s (V s + low k u) F - idealScore F))^2 := by
    rw [SpareEvents.changeAt,sq_abs,FreeColumns.retained,
      Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  simp_rw [he]
  apply mean_square
  intro u
  refine (centered k hk I.val F (fun s ↦ V s + low k u)).trans ?_
  have ha : 0 ≤ idealScore F := by
    rw [UniformCover.average]
    exact Finset.expect_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rw [← mul_assoc,← mul_assoc,show (4:ℝ)*2 = 8 by norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (SpareColumns.size I)) (by norm_num)) ha

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnEnergy
