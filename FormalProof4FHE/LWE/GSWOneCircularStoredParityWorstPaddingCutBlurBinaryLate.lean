import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryPrefix

/-! # Negligible signed influence after enough groups have been randomized -/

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




namespace Blur.Binary

local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

variable (a : Layout k m) (U : Finset (Fin (dimension k)))

theorem late (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (m : ℕ) (a : Layout i m) (B : Finset (Fin (dimension i)))
        (j : Fin (dimension i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        j ∉ B → insert j B ⊆ a.U → 4 * Amplify.dim i ≤ B.card →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |gain i a f (coarseUnit i) (rootRadius i) B j| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := restricted hl J
  have hh := negligible_ofReal_add hε hε
  refine ⟨_,negligible_ofReal_add hh hh,h.mono ?_⟩
  intro i hi' m a B j f hj hb ha hf
  have ht := hi' m a B f ((Finset.subset_insert j B).trans hb) ha hf
  have hu := hi' m a (insert j B) f hb
    (ha.trans (Finset.card_le_card (Finset.subset_insert _ _))) hf
  rw [gain_eq _ _ _ _ _ _ _ hj,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),two_mul]
  have hv := (abs_sub_le _ (density f) (progress i a f (coarseUnit i) (rootRadius i) (insert j B))).trans
    (add_le_add ht ((abs_sub_comm _ _).le.trans hu))
  exact add_le_add hv hv

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
