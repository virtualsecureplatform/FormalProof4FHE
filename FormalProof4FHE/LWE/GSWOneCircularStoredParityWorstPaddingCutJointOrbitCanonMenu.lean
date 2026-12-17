import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonOverlap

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
variable (p : Pairing k) (c : Edge k → ZMod (radixSize k))
variable {m : ℕ} (B : Fin m → ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)
variable (S : Fin m → Finset (Fin (dimension k)))

noncomputable def exception :=
  observe k p c (fun s X ↦ flag
    (∃ j, atypical k (S j).card (hitCount k (S j) s (B j X))))

theorem menu_le : exception k p c B S ≤ ∑ j, deviation k p c (B j) (S j) := by
  simp only [exception,deviation,observe,← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro r _
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro x _
  unfold flag
  split
  next he =>
    obtain ⟨j,hj⟩ := he
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ j))
    exact le_of_eq (ite_eq_left hj).symm
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem menu_bound (hl : Hard dimension) (J R : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (c : Edge i → ZMod (radixSize i))
        (G : Fin (R.eval i) → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        (∀ j o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ G j X o} (J.eval i)) →
        8 * Amplify.dim i ≤ p.left.card → ∀ U : Fin (R.eval i) → Finset (Fin (dimension i)),
          (∀ j, 2 ≤ (U j).card) → exception i p c G U ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := overlap_bound hl J
  refine ⟨_,scaled R hε,?_⟩
  filter_upwards [h] with i hi'
  intro a z G hg ha U hu
  refine (menu_le i a z G U).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hi' a z (G j) (hg j) ha (U j) (hu j))

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
