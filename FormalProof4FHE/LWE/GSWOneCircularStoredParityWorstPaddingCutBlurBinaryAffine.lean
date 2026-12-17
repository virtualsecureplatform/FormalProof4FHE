import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryCoins

/-! # Affine simulation on a subset of matching guesses -/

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

noncomputable def plan (t e : Secret k) : Rows :=
  table k a (correction k a t e) (maskOff k a.U e)

noncomputable def perturb (z : Secret k) (X : PairRows) :=
  move k a (secretOffset k a z) X

theorem simulate (s t : Secret k) (h : U ⊆ aligned k a t) (d : ℕ) (e : Edge k → ℤ)
    (F : (PairRows) → ℝ) :
    (𝔼 A : PairMasks, F (perturb k a (flip k s t) (coarseView k d A s e))) =
      𝔼 A : PairMasks, F (respond k (fun _ ↦ plan k a t (maskOff k U s)) s
        (deletePair k s (coarseView k d A s e))) := by
  simpa only [correction_eq k a U s t h,plan,exterior k a U s t h,perturb] using
    actual_mean k a s (correction k a t (maskOff k U s)) d e F

omit [NeZero u] in
theorem action (z : Secret k) (X : PairRows) (l : Edge k) :
    (perturb k a z X).2 l = ((X.2 l).1 +
      (if insidePair k a.U l ∧ z l.val.2 = true then Pi.single l.val.1 1 else 0),
        (X.2 l).2) := by
  by_cases h : insidePair k a.U l
  · simp only [perturb,move,displacement,dite_eq_left h,offset_on]
    cases z l.val.2 <;> simp [h]
  simp [perturb,move,displacement,h]

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
