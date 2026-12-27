import FormalProof4FHE.LWE.GSWOneCircularPairBalanceFormula

/-! # Statistical bounds from balancing the two coordinates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairBalance
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open NativePublic (rowMask row_phase)
open PairMarginal (value write)
open Extrapolate (score)

/-! ## Statistical cancellation and replacement from the conditional means -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k

local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "adv" => advantage (native k) N pub (fresh k)

theorem compare (D F : offer) (h : ∀ s, ∃ p, ∀ X, residual k D p s X = residual k F p s X) :
    adv D = adv F := by
  choose p hp using h
  change |score realView D - score zeroView D| = |score realView F - score zeroView F|
  rw [formula k D p,formula k F p]
  simp_rw [hp]

theorem bound (D : offer) (ρ : Ks → ℝ)
    (h : ∀ s, ∃ p, ∀ X, |residual k D p s X| ≤ ρ s) : adv D ≤ 𝔼 s, ρ s := by
  choose p hp using h
  change |score realView D - score zeroView D| ≤ _
  rw [formula k D p]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_)
  refine le_trans (b := expectation Noise (fun _ ↦ ρ s)) ?_ (expectation_const _ _).le
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hp s _) ENNReal.toReal_nonneg

theorem perfect (D : offer) (h : ∀ s, ∃ p, ∀ X, residual k D p s X = 0) :
    adv D = 0 := by
  change |score realView D - score zeroView D| = 0
  refine le_antisymm ?_ (abs_nonneg _)
  refine (bound k D (fun _ ↦ 0) ?_).trans (Finset.expect_const Finset.univ_nonempty _).le
  intro s
  obtain ⟨p,hp⟩ := h s
  exact ⟨p,fun X ↦ by rw [hp,abs_zero]⟩

end

/-! ## Equal row and column means of the response table -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k

local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

local notation "adv" => advantage (native k) N pub (fresh k)

def Balanced (D : offer) (p : I) :=
  ∀ X, ∃ c : ℝ, (∀ u, (𝔼 v, value k D p X u v) = c) ∧
    ∀ v, (𝔼 u, value k D p X u v) = c

theorem independent (D : offer) (p : I) (s : Ks) (X : Obs) :
    value k D p (X + offset k s) = value k D p X := by
  funext u v
  simp only [value,write,Prod.fst_add,offset,add_zero]

theorem flat (D : offer) (p : I) (h : Balanced k D p) (s : Ks) (X : Obs) :
    residual k D p s X = 0 := by
  obtain ⟨_,hu,hv⟩ := h X
  cases hs : s p <;> simp [residual,average,hs,independent k D p s X,hu,hv]

theorem balanced (D : offer) (p : I) (h : Balanced k D p) : adv D = 0 :=
  perfect k D (fun s ↦ ⟨p,flat k D p h s⟩)

theorem latin (D : offer) (p : I) (h : ∀ X, ∃ (φ : Y → ℝ) (f : Y → Y → Y),
    (∀ u, Function.Bijective (f u)) ∧ (∀ v, Function.Bijective (fun u ↦ f u v)) ∧
    ∀ u v, value k D p X u v = φ (f u v)) : adv D = 0 := by
  apply balanced k D p
  intro X
  obtain ⟨φ,f,hu,hv,he⟩ := h X
  exact ⟨𝔼 x, φ x,fun u ↦ Fintype.expect_equiv (Equiv.ofBijective _ (hu u)) _ φ
    (fun v ↦ he u v),fun v ↦ Fintype.expect_equiv (Equiv.ofBijective _ (hv v)) _ φ
      (fun u ↦ he u v)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairBalance
