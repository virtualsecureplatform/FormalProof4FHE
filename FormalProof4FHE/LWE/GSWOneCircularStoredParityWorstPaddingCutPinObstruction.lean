import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinClique

/-! # A necessary condition for failure of fresh circular security -/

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

local notation "Pad" => Edge k → Fin N → Z
local notation "Pins" => Fin N → Bool

attribute [local irreducible] genuineReject density in
theorem clique_obstruction {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim) (hn : ¬Circular) :
    ∃ L : Polynomial ℕ, ∀ M J R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (L.eval i) ∧
        ((R.eval i : ℕ):ℝ) * (genuineReject i f (coarseUnit i) (rootRadius i) + density f) < 1 ∧
        ∀ U : Finset (Fin (dimension i)), U.card = dim i → ¬CliqueReader i U M J f := by
  have hh : ¬WeakDensity := fun h ↦ hn (circular_of_weak_density
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hfit hl) h)
  unfold WeakDensity at hh
  obtain ⟨L,hL⟩ := not_forall.mp hh
  refine ⟨L,?_⟩
  intro M J R
  obtain ⟨ε,hε,h⟩ := clique_pseudorandom hl M J L
  intro hno
  apply hL
  refine ⟨R+2,?_⟩
  filter_upwards [hno,h,eventually_small (scaled 2 hε)] with i hi' ht he
  intro f hf
  by_contra! ha
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat,Nat.cast_add,Nat.cast_ofNat] at ha he
  let x := genuineReject i f (coarseUnit i) (rootRadius i) + density f
  change (((R.eval i : ℕ) : ℝ) + 2) * x < 1 at ha
  have hr := Nat.cast_nonneg (α := ℝ) (R.eval i)
  apply hi'
  refine ⟨f,hf,?_,?_⟩
  · change ((R.eval i : ℕ) : ℝ) * x < 1
    rcases le_total 0 x with hx | hx
    · linarith only [ha,hx]
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hr hx) one_pos
  intro U hu hc
  have h1 := (abs_le.mp (ht U f hu hf hc)).2
  have hx : 1 < 2*x := by unfold x; linarith only [he,h1]
  linarith only [ha,hx,mul_nonneg hr (show 0 ≤ x by linarith only [hx])]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
