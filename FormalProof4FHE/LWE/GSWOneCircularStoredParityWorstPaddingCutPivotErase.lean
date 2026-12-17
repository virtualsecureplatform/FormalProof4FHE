import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotPublic

/-! # A uniform translation removes every product for each fixed secret -/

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


local notation "Tape" => Edge k → Z
variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

noncomputable def readout (r : ℕ) (z : Tape) (X : PairRows) :=
  unitDifference k j f (expose k j π r z X)

noncomputable def visible (r : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1), 𝔼 z : Tape,
    readout k j π f r z (trimmed k (pairEnds k j) s (coarseView k d A s (integerBox k b x)))

theorem end_visible :
    visible k j π f d b E₀ = trimGap k (pairEnds k j) j f d b := by
  simp only [visible,readout,complete,Finset.expect_const Finset.univ_nonempty,trimGap]

omit [NeZero u] in
theorem erase (s : Secret k) (X : PairRows) :
    (𝔼 z : Tape, readout k j π f 0 z (trimmed k (pairEnds k j) s X)) =
      𝔼 z : Tape, unitDifference k j f (upperTranslate k (deletePair k s X) (hide k j π 0 z)) := by
  exact Fintype.expect_equiv (Equiv.addRight (products k j s)) _ _
    (fun z ↦ congrArg (unitDifference k j f) (blind k j π s z X))

def addPlan (z : Tape) : LowPlan k u := fun _ l ↦ (0,z l)

omit [NeZero u] in
theorem add_plan (z : Tape) (s : Secret k) (X : PairRows) :
    respond k (addPlan k z) s X = upperTranslate k X z := by
  simp [respond,planValue,upperTranslate,addPlan]

omit [NeZero u] in
theorem slide_vec (z : Tape) (X : PairRows) :
    slide k (Pi.single j 1) (upperTranslate k X z) =
      upperTranslate k X (z + Pi.single j 1) := by
  refine Prod.ext rfl ?_
  funext l
  by_cases hh : l = j
  · subst l
    simp [slide,changeUpper,upperTranslate,offsetTable,add_assoc]
  simp [slide,changeUpper,upperTranslate,offsetTable,Pi.single_eq_of_ne hh]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
