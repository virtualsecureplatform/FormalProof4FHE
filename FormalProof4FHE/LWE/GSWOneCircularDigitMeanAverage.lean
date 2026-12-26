import FormalProof4FHE.LWE.GSWOneCircularDigitOwnerSecurity

/-! # Walsh coefficients averaged over independent uniform public inputs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitMean
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block hiding probe
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeFixedBody (patch)
open DigitSlice (maskAt addAt draw slice avg layer_half coefficient)
open DigitOwner (table Allow)
open NativeDiagonal (probe)

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k

local notation "Family" => Correction.Affine.Body k → PlantedMasks.Mask k →
  Bits (dimension k) → Bits (dimension k) → ℝ

/-- Only the mean absolute value is charged. A different public
instance may have a completely different allowance. -/
def Bounded (G : Family) (ε : ℝ) :=
  (𝔼 y, 𝔼 A, 𝔼 s, |probe s (G y A s)|) ≤ ε

theorem average {U : Type} [Fintype U] [Nonempty U] (G : U → Family) {ε : ℝ}
    (h : ∀ u, Bounded k (G u) ε) :
    Bounded k (fun y A s x ↦ 𝔼 u, G u y A s x) ε := by
  unfold Bounded
  have he (y : Body) (A : Mask) (s : Ks) :
      |probe s (fun x ↦ 𝔼 u, G u y A s x)| ≤ 𝔼 u, |probe s (G u y A s)| := by
    unfold probe
    simp only [Finset.mul_expect]
    rw [Finset.expect_comm]
    exact Finset.abs_expect_le _ _
  refine (Finset.expect_le_expect fun y _ ↦
    Finset.expect_le_expect fun A _ ↦ Finset.expect_le_expect fun s _ ↦ he y A s).trans ?_
  have sw (y : Body) (A : Mask) :
      (𝔼 s, 𝔼 u, |probe s (G u y A s)|) = 𝔼 u, 𝔼 s, |probe s (G u y A s)| :=
    Finset.expect_comm _ _ _
  have sw' (y : Body) :
      (𝔼 A, 𝔼 u, 𝔼 s, |probe s (G u y A s)|) = 𝔼 u, 𝔼 A, 𝔼 s, |probe s (G u y A s)| :=
    Finset.expect_comm _ _ _
  simp_rw [sw,sw']
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ ↦ h u

theorem half (G H : Family) {ε : ℝ} (hg : Bounded k G ε) (hh : Bounded k H ε) :
    Bounded k (fun y A s x ↦ (G y A s x - H y A s x)/2) ε := by
  have le (y : Body) (A : Mask) (s : Ks) :
      |probe s (fun x ↦ (G y A s x - H y A s x)/2)| ≤
        (|probe s (G y A s)| + |probe s (H y A s)|) * (2:ℝ)⁻¹ := by
    have e : probe s (fun x ↦ (G y A s x - H y A s x)/2) =
        (probe s (G y A s) - probe s (H y A s)) * (2:ℝ)⁻¹ := by
      simp only [probe,div_eq_mul_inv,← mul_assoc,mul_sub,
        ← Finset.expect_mul,Finset.expect_sub_distrib]
    rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2⁻¹)]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
  unfold Bounded at *
  refine (Finset.expect_le_expect fun y _ ↦
    Finset.expect_le_expect fun A _ ↦ Finset.expect_le_expect fun s _ ↦ le y A s).trans ?_
  simp only [← Finset.expect_mul,Finset.expect_add_distrib]
  linarith

/-- The base mask and public responses have the ordinary independent
uniform law. Every private row may be chosen separately. -/
def Price (F : Fun) (i : Pos) (c : Col) (j : ℕ) (ε : ℝ) :=
  ∃ a : (Body) → (Mask) → ℝ, (𝔼 y, 𝔼 A, a y A) ≤ ε ∧ ∀ y A (t : Replies),
    (𝔼 s, |probe s (table k F i c j A y (t s))|) ≤ a y A

theorem shifted_table (F : Fun) (i : Pos) (c : Col) (j : ℕ) {ε : ℝ}
    (h : Price k F i c j ε) (t : (Body) → (Mask) → Replies) (u : V) (z : R) :
    Bounded k (fun y A s x ↦ F ((A + patch k i (t y A s),y) +
      addAt k c (draw k j x u) z)) ε := by
  obtain ⟨a,ha,ht⟩ := h
  let B := maskAt k c ((2:R)^(j+1) • u)
  let w : Body := Pi.single c z
  have he (y : Body) (A : Mask) (s x : Ks) :
      F ((A + patch k i (t y A s),y) + addAt k c (draw k j x u) z) =
        table k F i c j (A+B) (y+w) (t y A s) x := by
    change F (A + patch k i (t y A s) + maskAt k c (draw k j x u),y+w) = _
    unfold DigitOwner.table draw B
    rw [DigitSlice.mask_add]
    congr 2
    abel
  unfold Bounded
  simp_rw [he]
  refine (Finset.expect_le_expect fun y _ ↦ Finset.expect_le_expect
    fun A _ ↦ ht (y+w) (A+B) (t y A)).trans ?_
  refine le_trans (le_of_eq ?_) ha
  refine Fintype.expect_equiv (Equiv.addRight w) _ _ fun y ↦ ?_
  exact Fintype.expect_equiv (Equiv.addRight B) _ _ fun _ ↦ rfl

theorem sliced (F : Fun) (i : Pos) (c : Col) (j : ℕ) {ε : ℝ}
    (h : Price k F i c j ε) (t : (Body) → (Mask) → Replies) :
    Bounded k (fun y A s x ↦ slice k F c j (A + patch k i (t y A s),y) x) ε := by
  have ha (u : V) (z : R) : Bounded k (fun y A s x ↦ avg k (j+1)
      (fun a ↦ F ((A + patch k i (t y A s),y) + addAt k c (draw k j x u) a)) z) ε :=
    average k (fun r y A s x ↦ F ((A + patch k i (t y A s),y) + addAt k c (draw k j x u)
      (z + 2^(j+1)*r))) (fun _ ↦ shifted_table k F i c j h t u _)
  unfold slice
  simp only [layer_half]
  exact average k _ (fun u ↦ half k _ _ (ha u 0) (ha u _))

theorem allowance (F : Fun) (i : Pos) (c : Col) (j : ℕ) {ε : ℝ}
    (h : Price k F i c j ε) : Allow k F i c j ε := by
  choose v _ hv using fun s ↦ Finset.exists_max_image Finset.univ
    (fun z ↦ |coefficient k F s c j z|) Finset.univ_nonempty
  let H := DigitOwner.scoreAt k F i c j v
  have hs : (𝔼 y, 𝔼 A, 𝔼 s, |H s y A|) ≤ ε :=
    sliced k F i c j h (fun y A s ↦ y - (binaryEmbed s ᵥ* A + v s))
  refine ⟨fun s ↦ 𝔼 y, 𝔼 A, |H s y A|,?_,fun s ↦ ⟨?_,?_⟩⟩
  · have he (y : Body) : (𝔼 s, 𝔼 A, |H s y A|) = 𝔼 A, 𝔼 s, |H s y A| :=
      Finset.expect_comm _ _ _
    rw [Finset.expect_comm]
    simp_rw [he]
    exact hs
  · exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  intro hi z
  have ht := hv s z (Finset.mem_univ _)
  rw [DigitOwner.value k F i c j v s hi] at ht
  refine ht.trans ((Finset.abs_expect_le _ _).trans ?_)
  exact Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _

end FormalProof4FHE.LWE.GSWOneCircular.DigitMean
