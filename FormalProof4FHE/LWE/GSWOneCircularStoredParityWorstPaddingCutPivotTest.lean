import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotNoise

/-! # A public four-evaluation comparison with a single random high-body shift -/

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

noncomputable def publicTest (r : Fin E₀) (z : Tape) (X : PairRows) :=
  let Y := expose k j π (r.val+1) z X
  unitDifference k j f Y - unitDifference k j f
    (upperTranslate k Y (Pi.single (π.symm r) (hide k j π r.val z (π.symm r))))

noncomputable def score (r : Fin E₀) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1), 𝔼 z : Tape,
    publicTest k j π f r z (trimmed k (pairEnds k j) s (coarseView k d A s (integerBox k b x)))

theorem score_eq (r : Fin E₀) :
    score k j π f d b r = visible k j π f d b (r.val+1) - visible k j π f d b r.val := by
  simp only [score,visible,readout,publicTest,restore k j π r,Finset.expect_sub_distrib]

theorem public_sum :
    (E₀ : ℝ) * (𝔼 r, score k j π f d b r) =
      trimGap k (pairEnds k j) j f d b - visible k j π f d b 0 := by
  have hp : 0 < E₀ := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ (by positivity)]
  simp only [score_eq]
  rw [Finset.sum_fin_eq_sum_range,← end_visible k j π f d b,
    ← Finset.sum_range_sub (visible k j π f d b) E₀]
  exact Finset.sum_congr rfl fun _ hi ↦ dite_eq_left (Finset.mem_range.mp hi)


end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
