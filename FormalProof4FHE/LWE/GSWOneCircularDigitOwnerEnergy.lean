import FormalProof4FHE.LWE.GSWOneCircularDigitSliceSecurity

/-! # Walsh energy with public responses and one private mask row -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOwner
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open IntervalBits (frame mass out)
open NativeDiagonal (energy energy_mean)
open NativeFixedBody (patch relocate)
open DigitSlice (maskAt addAt draw slice weight avg layer layer_half
  coefficient half_energy shifted Flat line column unit room bill residual)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

/-! ## Fixing every response and changing only one mask row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Raw" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k

/-- Reinterpret the second input as an additive update of row i.
The complete response vector y can be fixed in advance. -/
def install (F : Fun) (i : Pos) (y : Body) (X : Raw) :=
  F (X.1 + patch k i X.2,y)

def AtRow (F : Fun) (i : Pos) (c : Col) (j : ℕ) (L : ℝ) :=
  ∀ y, Flat k (install k F i y) c j L

theorem move (F : Fun) (i : Pos) (c : Col) (j : ℕ) {L : ℝ}
    (h : AtRow k F i c j L) (A : Mask) (y : Body) (t : Replies) (u : V) (z : R) :
    energy (fun s x ↦ F ((A + patch k i (t s),y) + addAt k c (draw k j x u) z)) ≤ L := by
  have he : (fun s x ↦ F ((A + patch k i (t s),y) + addAt k c (draw k j x u) z)) =
      (fun s x ↦ install k F i (y + Pi.single c z)
        ((A,t s) + addAt k c (draw k j x u) 0)) := by
    funext s x
    change F (A + patch k i (t s) + maskAt k c (draw k j x u),y + Pi.single c z) =
      F (A + maskAt k c (draw k j x u) + patch k i (t s + Pi.single c 0),y + Pi.single c z)
    rw [Pi.single_zero,add_zero,add_right_comm]
  rw [he]
  exact shifted k _ c j (h _) A t u 0

theorem energy_at (F : Fun) (i : Pos) (c : Col) (j : ℕ) {L : ℝ}
    (h : AtRow k F i c j L) (A : Mask) (y : Body) (t : Replies) :
    energy (fun s x ↦ slice k F c j (A + patch k i (t s),y) x) ≤ L := by
  have ha (u : V) (z : R) : energy (fun s x ↦ avg k (j+1)
      (fun a ↦ F ((A + patch k i (t s),y) + addAt k c (draw k j x u) a)) z) ≤ L :=
    energy_mean (fun r s x ↦ F ((A + patch k i (t s),y) + addAt k c (draw k j x u)
      (z+2^(j+1)*r))) (fun _ ↦ move k F i c j h A y t u _)
  unfold slice
  simp only [layer_half]
  exact energy_mean _ (fun u ↦ half_energy k _ _ (ha u 0) (ha u _))

noncomputable def scoreAt (F : Fun) (i : Pos) (c : Col) (j : ℕ) (v : Replies)
    (s : Ks) (y : Body) (A : Mask) :=
  DigitSlice.weight k F s c j (A + patch k i (y-(binaryEmbed s ᵥ* A + v s)),y)

theorem value (F : Fun) (i : Pos) (c : Col) (j : ℕ) (v : Replies)
    (s : Ks) (hs : s i = true) :
    coefficient k F s c j (v s) = 𝔼 y, 𝔼 A, scoreAt k F i c j v s y A :=
  relocate k i s hs (v s) (fun A y ↦ DigitSlice.weight k F s c j (A,y))

end

/-! ## A single row pays for all phases at the active secrets -/

section

variable (k : ℕ)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k
local notation "Card" => (Fintype.card (Bits (dimension k)) : ℝ)

noncomputable def average (F : Fun) (i : Pos) (c : Col) (j : ℕ) (v : Replies) (s : Ks) :=
  𝔼 y, 𝔼 A, scoreAt k F i c j v s y A

theorem selected (F : Fun) (i : Pos) (c : Col) (j : ℕ) {L : ℝ}
    (h : AtRow k F i c j L) (v : Replies) :
    ∑ s, (average k F i c j v s)^2 ≤ L := by
  let H := scoreAt k F i c j v
  have h1 (s : Ks) : (average k F i c j v s)^2 ≤ 𝔼 y, 𝔼 A, (H s y A)^2 := by
    refine (HelperEntropy.square_mean Finset.univ_nonempty (fun y ↦ 𝔼 A, H s y A)).trans ?_
    exact Finset.expect_le_expect fun y _ ↦
      HelperEntropy.square_mean Finset.univ_nonempty (H s y)
  refine (Finset.sum_le_sum fun s _ ↦ h1 s).trans ?_
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro y _
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦
    energy_at k F i c j h A y (fun s ↦ y - (binaryEmbed s ᵥ* A + v s))

theorem envelope (F : Fun) (i : Pos) (c : Col) (j : ℕ) {L ε : ℝ}
    (h : AtRow k F i c j L) (he : 0 ≤ ε) (hL : L ≤ ε^2 * Card) :
    ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ ε ∧ ∀ s, 0 ≤ a s ∧
      (s i = true → ∀ z, |coefficient k F s c j z| ≤ a s) := by
  choose v _ hv using fun s ↦ Finset.exists_max_image Finset.univ
    (fun z ↦ |coefficient k F s c j z|) Finset.univ_nonempty
  let a := fun s ↦ |average k F i c j v s|
  refine ⟨a,?_,fun s ↦ ⟨abs_nonneg _,?_⟩⟩
  · have ha : (𝔼 s, a s)^2 ≤ ε^2 := by
      refine (HelperEntropy.square_mean Finset.univ_nonempty a).trans ?_
      simp only [Fintype.expect_eq_sum_div_card,a,sq_abs]
      exact (div_le_iff₀ (by positivity : 0 < Card)).mpr ((selected k F i c j h v).trans hL)
    exact le_of_sq_le_sq ha he
  intro hs z
  have hu := hv s z (Finset.mem_univ _)
  rw [value k F i c j v s hs] at hu
  exact hu

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitOwner
