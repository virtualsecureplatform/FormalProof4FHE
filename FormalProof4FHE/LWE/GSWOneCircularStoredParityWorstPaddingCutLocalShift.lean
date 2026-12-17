import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMatchAffine

/-! # Move all quadratic terms into a single candidate-dependent input shift -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


noncomputable def fullLayout := canonical k Finset.univ

noncomputable def candidateTest (f : (PairRows) → Bool) (s : Secret k) (X : PairRows) :=
  f (move k (fullLayout k) (-secretOffset k (fullLayout k) s) X)

theorem shift_density (f : (PairRows) → Bool) (s : Secret k) :
    density (candidateTest k f s) = density f := by
  let z := secretOffset k (fullLayout k) s
  let e : (PairRows) ≃ (PairRows) :=
    ⟨move k (fullLayout k) (-z),move k (fullLayout k) z,
      fun X ↦ by rw [← move_add,neg_add_cancel,move_zero],
      fun X ↦ by rw [← move_add,add_neg_cancel,move_zero]⟩
  exact Fintype.expect_equiv e _ _ (fun _ ↦ rfl)

theorem all_zero (s : Secret k) :
    table k (fullLayout k) 0 (maskOff k (fullLayout k).U s) = 0 := by
  funext l
  have h : insidePair k (fullLayout k).U l := by simp [insidePair,fullLayout,canonical]
  simp [table,h]

theorem full_mean (f : (PairRows) → Bool) (s : Secret k) (d : ℕ) (e : Edge k → ℤ) :
    (𝔼 A : PairMasks, flag (f (coarseView k d A s e) = true)) =
      𝔼 A : PairMasks, flag (candidateTest k f s (respond k (fun _ ↦ 0) s
        (deletePair k s (coarseView k d A s e))) = true) := by
  have h := actual_mean k (fullLayout k) s 0 d e
    (fun X ↦ flag (candidateTest k f s X = true))
  simpa only [all_zero,candidateTest,add_zero,← move_add,add_neg_cancel,move_zero] using h

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
