import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutImageBudget

/-! # Success of a public affine image test costs at most the decoder error plus negligible slack -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur


structure ImageTest (budget : ℕ) where
  U : Finset (Fin N)
  card : U.card = hiddenSize k
  cols : ℕ
  room : cols + U.card + k ≤ N
  C : Secret k ↪ (Word)
  A : (Tr) → Matrix (Fin N) (Fin cols) Bin
  b : (Tr) → Word
  entries : Eigen.Entries (Src) A budget
  offset : ∀ j, Eigen.Bit (Src) (fun X ↦ b X j) budget

noncomputable def imageHit (g : (Tr) → Secret k) (p : ImageTest k n) :=
  plug k g p.U (spaceTest k p.C p.A p.b)

theorem hit_iff (g : (Tr) → Secret k) (p : ImageTest k n) (Y : Tr) :
    let X := adjusted k p.U (g Y) Y
    spaceTest k p.C p.A p.b (maskOff k p.U (g Y)) X = true ↔
      ∃ x, p.A X *ᵥ x = p.C (maskOff k p.U (g Y)) - p.b X :=
  space_iff k _ _ _

theorem image_bound (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i)
        (p : ImageTest i (K.eval i)),
        imageHit i g p ≤ coarseLoss i (coarseUnit i) g (rootRadius i) + ε i := by
  obtain ⟨ε,hε,h⟩ := plug_upper hl (imageCost K)
  refine ⟨_,negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hε,h.mono ?_⟩
  intro i hi g p
  have hm : p.cols ≤ dimension i := by have := p.room; omega
  let v : Voter i ((imageCost K).eval i) :=
    ⟨p.U,spaceTest i p.C p.A p.b,p.card,fun t ↦
      (space_build i p.C p.A p.b p.entries p.offset t).budget (membership_le i K hm)⟩
  exact (hi g v).trans (add_le_add le_rfl (add_le_add
    (space_uniform i p.U p.C p.A p.b p.room) le_rfl))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
