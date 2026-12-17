import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixDyadic

/-! # Dyadic noise for the reduced key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)

def dyadicError (a : U) : b₀ := fun i ↦ ↑(a i).val - Rad


theorem embedded_dyadic (F : (b₀) → ℝ) (hn : ∀ v, 0 ≤ F v) :
    density k * (expectation ($ᵗ U) fun a ↦ F (dyadicError k a)) ≤
    expectation idealNoise (fun e ↦ F (downWord k ∘ e)) := by
  have he : (expectation ($ᵗ ((U) × V)) fun x ↦ F (dyadicError k x.1)) =
      expectation ($ᵗ U) (fun a ↦ F (dyadicError k a)) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      ← Finset.univ_product_univ,Finset.expect_product]
    simp only [Finset.expect_const Finset.univ_nonempty]
  rw [← he,← expectation_congr_evalDist (IntervalCover.law (q := modulus k) (m := M) wide),
    expectation_map,SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (dyadicTape k)))
    (f := fun e ↦ F (downWord k ∘ IntervalCover.errors wide e)) (fun _ _ _ ↦ hn _)
  rw [Finset.sum_image (tape_injective k).injOn] at hs
  have ht (x : (U) × V) :
      downWord k ∘ IntervalCover.errors wide (dyadicTape k x) = dyadicError k x.1 :=
    funext fun i ↦ pair_down k (x.1 i) (x.2 i)
  simp only [ht] at hs
  unfold density
  rw [div_mul_div_comm,mul_comm (Fintype.card (Tickets M wide) : ℝ),
    mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right hs (by positivity)

theorem dyadic_upper (P : (b₀) → Prop) :
    (expectation ($ᵗ U) fun a ↦ if P (dyadicError k a) then (1:ℝ) else 0) ≤
    (expectation idealNoise fun e ↦ if P (downWord k ∘ e) then (1:ℝ) else 0) +
      (M:ℝ)*(1/(2*(wide:ℝ)+1)) := by
  let F := fun v ↦ if P v then (1:ℝ) else 0
  have h := embedded_dyadic k F (fun _ ↦ by unfold F; split <;> norm_num)
  let a := expectation ($ᵗ U) fun x ↦ F (dyadicError k x)
  have ha : a ∈ Set.Icc (0:ℝ) 1 := event_range _ (fun x ↦ P (dyadicError k x))
  have hd := (mul_le_mul_of_nonneg_right (density_lower k) ha.1).trans
    (mul_le_of_le_one_right (by positivity) ha.2)
  change a ≤ expectation idealNoise (fun e ↦ F (downWord k ∘ e)) + _
  change density k * a ≤ _ at h
  linarith only [h,hd]

theorem complementary {Y : Type} [Fintype Y] (μ : ProbComp Y) (P : Y → Prop) :
    (expectation μ fun y ↦ if P y then (1:ℝ) else 0) +
    (expectation μ fun y ↦ @ite ℝ (¬P y) (Classical.propDecidable _) 1 0) = 1 := by
  rw [← expectation_add]
  conv_rhs => rw [← expectation_const μ 1]
  apply congrArg (expectation _)
  funext y
  by_cases h : P y <;> simp [h]

theorem dyadic_gap (P : (b₀) → Prop) :
    |(expectation ($ᵗ U) fun a ↦ if P (dyadicError k a) then (1:ℝ) else 0) -
      (expectation idealNoise fun e ↦ if P (downWord k ∘ e) then (1:ℝ) else 0)| ≤
      (M:ℝ)*(1/(2*(wide:ℝ)+1)) := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (dyadic_upper k P),?_⟩
  linarith only [dyadic_upper k (fun v ↦ ¬P v),
    complementary ($ᵗ U) (fun a ↦ P (dyadicError k a)),
    complementary idealNoise (fun e ↦ P (downWord k ∘ e))]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
