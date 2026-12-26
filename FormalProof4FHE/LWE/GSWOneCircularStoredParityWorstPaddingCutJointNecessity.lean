import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointGuarantee

open Filter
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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

/-! # Necessary joint recovery behavior if the fresh GSW game fails -/

def Recoverable (f : (Tr) → Bool) :=
  ∀ (p : Pairing k) (B : Vertices), B ⊆ p.left → 4 * Amplify.dim k ≤ B.card →
    let n := (B ×ˢ B).card
    let m := labels k n
    ∃ j ∈ B ×ˢ B, j.1 < j.2 ∧ ∃ i < upperLength k, ∃ c : Offset, ∃ w,
      ∃ r : Fin (2^m) → (Fin m → Z) × Z, 1 / (denominator k n:ℝ) <
        recovery k (parity k m) (scaledOffset k (pulse k p j 1) (2^i)) c
          2 w f (parityMenu k m) (coarseUnit k) (rootRadius k) r

attribute [local irreducible] recovery SliceScore.densityLoss progress

theorem necessary (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        SliceScore.densityLoss i f < 1/4 ∧ Recoverable i f := by
  obtain ⟨J,hJ⟩ := Rectangle.obstruction hl hn
  refine ⟨J,(hJ.and_eventually (eventually_ge_atTop 1)).mono ?_⟩
  rintro i ⟨⟨f,hf,hd,h⟩,hi'⟩
  refine ⟨f,hf,hd,?_⟩
  intro p B hb hc
  obtain ⟨S,_,_,hs,ha⟩ := h p (B ×ˢ B)
  obtain ⟨j,hj,hlt,hout,_⟩ := block i hi' J f hf p _ _ _ _ hs B
    (Finset.Subset.refl _) (ha B hb hc)
  exact ⟨j,hj,hlt,sensitive_recovery i p f _ _ hi' _ _ hs j hj hout⟩

theorem circular_of_list_bound (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        SliceScore.densityLoss i f < 1/4 → ¬ Recoverable i f) : Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := necessary hl hn
  obtain ⟨i,⟨f,hf,hd,hr⟩,hi'⟩ := (hJ.and_eventually (h J)).exists
  exact hi' f hf hd hr

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
