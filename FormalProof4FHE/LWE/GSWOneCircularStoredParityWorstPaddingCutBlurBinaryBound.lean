import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryTail

/-! # Bounding the binary perturbation experiment with exterior advice -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)




namespace Blur.Binary

local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

variable (a : Layout k m) (U : Finset (Fin (dimension k)))

theorem upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (m : ℕ) (a : Layout i m)
        (F : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        4 * Amplify.dim i ≤ a.U.card →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {F t} (J.eval i)) →
        rate i a F (coarseUnit i) (rootRadius i) ≤ outerDensity i a.U F + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (Amplify.amplified hl) 0 J
  have hs : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using hε
  refine ⟨_,negligible_ofReal_add hs
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.threshold,h.mono ?_⟩
  intro i hi' m a F ha hf
  rw [average,← add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (rare i a ha))
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret i))
    (outerDensity i a.U F + max (ε i) 0),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro t _
  by_cases ht : (aligned i a t).card < Amplify.dim i
  · have hd : 0 ≤ outerDensity i a.U F := by
      unfold outerDensity density
      apply Finset.expect_nonneg
      intro s _
      apply Finset.expect_nonneg
      intro X _
      unfold flag
      split <;> norm_num
    rw [flag,ite_eq_left ht]
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hd (le_max_right _ _)))
    unfold fixed trial
    apply Finset.expect_le Finset.univ_nonempty
    intro s _
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    apply Finset.expect_le Finset.univ_nonempty
    intro A _
    unfold flag
    split <;> norm_num
  obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq (not_lt.mp ht)
  have hp := hi' S (fun e _ ↦ plan i a t e) (fun e ↦ F (maskOff i a.U e)) hc
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hf _)
  rw [reference i a S F t hs] at hp
  rw [model i a S F _ _ t hs,flag,ite_eq_right ht,add_zero]
  exact hp.trans (add_le_add le_rfl (le_max_left _ _))

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
