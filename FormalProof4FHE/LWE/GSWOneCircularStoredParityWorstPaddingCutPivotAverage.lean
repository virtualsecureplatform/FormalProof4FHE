import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotStep

/-! # A uniform random position in a uniform random edge ordering -/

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


variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

theorem telescope :
    (E₀ : ℝ) * (𝔼 r, response k j π f d b r) =
      trimGap k (pairEnds k j) j f d b - level k j π f d b 0 := by
  have hp : 0 < E₀ := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ (by positivity)]
  simp only [step]
  rw [Finset.sum_fin_eq_sum_range,← finish k j π f d b,
    ← Finset.sum_range_sub (level k j π f d b) E₀]
  exact Finset.sum_congr rfl fun _ hi ↦ dite_eq_left (Finset.mem_range.mp hi)

noncomputable def randomResponse :=
  𝔼 σ : Ranking, 𝔼 r, response k j σ f d b r

theorem average :
    (E₀ : ℝ) * randomResponse k j f d b =
      trimGap k (pairEnds k j) j f d b - level k j (Fintype.equivFin _) f d b 0 := by
  let : Nonempty (Ranking) := ⟨Fintype.equivFin _⟩
  rw [randomResponse,Finset.mul_expect]
  simp only [telescope,level,first,Finset.expect_const Finset.univ_nonempty]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
