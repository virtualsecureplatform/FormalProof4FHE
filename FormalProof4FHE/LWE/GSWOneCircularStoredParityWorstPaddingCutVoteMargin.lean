import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVoteScore

/-! # A threshold may use the full secret, low rows and high masks -/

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
namespace Blur


def RanksBodies (p : Panel k n) (f : (Tr) → Bool) :=
  ∀ s (X Y : Tr), X.1 = Y.1 → (∀ l, (X.2 l).1 = (Y.2 l).1) →
    candidateTest k f s X = true → candidateTest k f s Y = false →
      1 ≤ votes k p s X - votes k p s Y

theorem ranks_of_threshold (p : Panel k n) (f : (Tr) → Bool)
    (θ : Secret k → ShortRows k (carryMod k) → High → ℝ)
    (ha : ∀ s X, candidateTest k f s X = true →
      θ s X.1 (fun l ↦ (X.2 l).1) + 1 ≤ votes k p s X)
    (hr : ∀ s X, candidateTest k f s X = false →
      votes k p s X ≤ θ s X.1 (fun l ↦ (X.2 l).1)) : RanksBodies k p f := by
  intro s X Y hl hm hX hY
  have hx := ha s X hX
  rw [hl,funext hm] at hx
  linarith only [hx,hr s Y hY]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
