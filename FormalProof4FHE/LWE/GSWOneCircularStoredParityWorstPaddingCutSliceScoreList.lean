import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreSubset

/-! # Partial disclosure and the list of compatible secrets -/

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
local notation "Vec" => Edge k → Z

namespace SliceScore

local notation "Profile" => Secret k → (Vec) → ℝ


def completions (U : Finset (Fin N)) (e : Secret k) :=
  Finset.univ.filter fun t : Secret k ↦ maskOff k U t = e

theorem mem_completions (U : Finset (Fin N)) (s : Secret k) :
    s ∈ completions k U (maskOff k U s) := by simp [completions]

theorem completions_bound (U : Finset (Fin N)) (e : Secret k) :
    (completions k U e).card ≤ 2^U.card := by
  let r := fun t : ↥(completions k U e) ↦ fun i : ↥U ↦ t.val i.val
  have hr : Function.Injective r := by
    intro t w h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ U
    · exact congrFun h ⟨i,hi⟩
    have he := (Finset.mem_filter.mp t.property).2.trans (Finset.mem_filter.mp w.property).2.symm
    simpa [maskOff,hi] using congrFun he i
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] using
    Fintype.card_le_of_injective r hr

noncomputable def shortScore (U : Finset (Fin N)) (e : Secret k)
    (f : (PairRows) → Bool) (X : PairRows) :=
  listScore k (completions k U e) (fun Y ↦ f (X.1,Y)) X.2

theorem short_uniform (U : Finset (Fin N)) (e : Secret k) (f : (PairRows) → Bool) :
    (𝔼 X, (shortScore k U e f X)^2) ≤ density f := by
  unfold density
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product]
  apply Finset.expect_le_expect
  intro h _
  exact list_energy k (completions k U e) (fun Y ↦ f (h,Y))

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
