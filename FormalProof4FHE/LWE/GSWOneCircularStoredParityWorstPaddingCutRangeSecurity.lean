import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRangeError

/-! # Hardness of recognizing the range of the decoder on hidden shifts -/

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



theorem recognition_bound (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i)
        (v : Voter i (K.eval i)),
        recognitionGap i g v ≤ coarseLoss i (coarseUnit i) g (rootRadius i) + ε i := by
  obtain ⟨ε,hε,h⟩ := signal_upper hl K
  refine ⟨_,negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible,?_⟩
  filter_upwards [h,hidden_sparse 4] with i hi hs
  intro g v
  have ht : 2*(i+1) ≤ dimension i := by
    rw [dim_formula]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hu := attainable_uniform i g v.U (by have := v.card; omega)
  have he : actual i (signal i v) ≤ outerDensity i v.U v.G + ε i :=
    hi v (Equiv.refl _) ⟨fun _ _ _ ↦ rfl,fun _ ↦ rfl⟩
  unfold recognitionGap
  linarith only [true_coverage i g v,false_coverage i g v,hu,he]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
