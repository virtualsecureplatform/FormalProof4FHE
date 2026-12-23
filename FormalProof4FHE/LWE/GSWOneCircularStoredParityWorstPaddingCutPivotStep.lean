import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotGraph

/-! # The effect of a single retained product on a separate challenge -/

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



namespace Pivot

local notation "Ranking" => Edge k ≃ Fin (Fintype.card (Edge k))
variable (j : Edge k) (π : Edge k ≃ Fin (Fintype.card (Edge k)))


variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

noncomputable def level (r : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    unitDifference k j f (view k j π r s (coarseView k d A s (integerBox k b x)))

noncomputable def mixed (l : Edge k) (X : PairRows) :=
  unitDifference k j f (slide k (Pi.single l 1) X) - unitDifference k j f X

noncomputable def response (r : Fin E₀) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    if active k j (π.symm r) s then
      mixed k j f (π.symm r) (view k j π r.val s (coarseView k d A s (integerBox k b x)))
    else 0

theorem step (r : Fin E₀) :
    response k j π f d b r = level k j π f d b (r.val+1) - level k j π f d b r.val := by
  simp only [response,level,← Finset.expect_sub_distrib,advance k j π r]
  refine Finset.expect_congr rfl fun A _ ↦ Finset.expect_congr rfl fun s _ ↦
    Finset.expect_congr rfl fun x _ ↦ ?_
  split <;> simp [mixed]

theorem finish :
    level k j π f d b E₀ = trimGap k (pairEnds k j) j f d b := by
  simp only [level,last,trimGap]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
