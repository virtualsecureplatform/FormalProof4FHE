import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterCriterion

/-! # Simultaneous necessary conditions for a failure of circular security -/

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




namespace Quarter

local notation "Rows" => ShortRows k D
local notation "Tape" => Edge k → Bool × Bool
local notation "Pattern" => Edge k → Bool
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

theorem obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (S : Finset (Edge i)),
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        4 * (((R.eval i : ℕ):ℝ)+1) * SliceScore.densityLoss i f < 1 ∧
        1/2 ≤ noisy i f (coarseUnit i) (rootRadius i) S ∧
        sensitive i f (coarseUnit i) (rootRadius i) S ∧
        ∀ U : Finset (Fin (dimension i)), U.card = Amplify.dim i →
          (((R.eval i : ℕ):ℝ)+1) * mass i (clique i U \ S) < 1 := by
  have hh : ¬Sparse := fun hs ↦ hn (circular_of_sparse hl hs)
  unfold Sparse at hh
  push Not at hh
  exact hh

theorem cover_size (K : Edges) (a : ℕ) (hm : ((a:ℝ)+1) * mass k K < 1)
    (B : Vertices) (hc : covers k B K) : a + 1 < 2^B.card := by
  have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (cover_mass k B K hc) (by positivity : 0 ≤ (a:ℝ)+1)) hm
  rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at hh
  exact_mod_cast hh

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
