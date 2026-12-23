import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotCriterion

/-! # Affine simulation of a shifted graph with an independent set -/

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

variable (U : Finset (Fin (dimension k))) (L : Edge k → Bool)

noncomputable def translated (z : Tape) (t : Secret k) : ShortRows k D :=
  fun l ↦ ((graphTable k U L t l).1,(graphTable k U L t l).2 + z l)

omit [NeZero u] in
theorem shifted (h : avoidsInside k U L) (z : Tape) (s : Secret k) (X : PairRows) :
    upperTranslate k (graphView k L s X) z =
      respond k (fun _ ↦ translated k U L z (maskOff k U s)) s (deletePair k s X) := by
  rw [graph_affine k U L s X h]
  refine Prod.ext rfl ?_
  funext l
  simp only [respond,planValue,upperTranslate,translated,Prod.mk.injEq,true_and]
  abel

noncomputable def accept (z : Tape) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (upperTranslate k (graphView k L s (coarseView k d A s (integerBox k b x))) z) = true)

theorem accept_eq (h : avoidsInside k U L) (z : Tape) :
    accept k f d b L z = outerCoarse k U (fun t _ ↦ translated k U L z t) (fun _ ↦ f) d b := by
  simp only [accept,outerCoarse,shifted k U L h]

theorem accept_not (z : Tape) :
    accept k (fun X ↦ !(f X)) d b L z + accept k f d b L z = 1 := by
  have ht (p : Bool) : flag ((!p) = true) = 1 - flag (p = true) := by
    cases p <;> simp [flag]
  simp only [accept,ht,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    sub_add_cancel]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
