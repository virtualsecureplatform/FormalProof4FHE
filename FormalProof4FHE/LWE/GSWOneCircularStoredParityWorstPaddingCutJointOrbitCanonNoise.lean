import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonFailure

open Filter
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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

namespace Orbit

namespace Canon
variable (G : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)

theorem checked (c : Offset) :
    shifted k G c ≤ value k (validateLow k (rootRadius k) G) (coarseUnit k) (rootRadius k) c := by
  unfold shifted win value Sample
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le_expect
  intro A _
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_le_expect
  intro s _
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_le_expect
  intro x _
  apply Finset.expect_le_expect
  intro B _
  unfold flag
  split
  next he =>
    unfold validateLow
    rw [he]
    split
    · exact le_rfl
    next hn => exact False.elim (hn (decide_eq_true (low_complete k (A,B) s (rootRadius k) x)))
  split <;> norm_num

noncomputable def noisy (p : Pairing k) (c : Offset) :=
  𝔼 r : Tape, shifted k G (shift k p (draw k r) + c)

theorem noisy_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ G X o} (P.eval i)) →
        ∀ p : Pairing i, 4 * Amplify.dim i ≤ p.left.card → ∀ c, noisy i G p c ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := Rectangle.upper hl (testCost P)
  obtain ⟨δ,hδ,ht⟩ := affine_pseudorandom hl 0 (testCost P)
  obtain ⟨η,hη,ha⟩ := affine_accept_small hl 0 P
  refine ⟨_,negligible_ofReal_add hε (negligible_ofReal_add hδ hη),?_⟩
  filter_upwards [h,ht,ha] with i hi' ht' ha'
  intro g hg p hp c
  have hv := validate_low_gates i g P hg (rootRadius i)
  have hz : PlanSize i (u := carryMod i) (lowLength i) (upperLength i)
      ((0 : Polynomial ℕ).eval i) (fun _ ↦ 0) := by
    rw [Polynomial.eval_zero]
    exact flat_plan i _ _ _
  have hd := (abs_le.mp (ht' _ _ hz hv)).1
  have hb := ha' _ _ hz hg
  have hu := hi' p c (fun _ ↦ validateLow i (rootRadius i) g) hp (fun _ ↦ hv)
  simp only [ideal,Finset.expect_const Finset.univ_nonempty,← full] at hu
  refine le_trans (Finset.expect_le_expect (fun r _ ↦ checked i g (shift i p (draw i r) + c))) ?_
  linarith only [hu,hd,hb]

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
