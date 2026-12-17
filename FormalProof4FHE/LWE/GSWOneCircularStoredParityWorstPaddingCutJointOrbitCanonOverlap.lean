import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonPartition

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
variable (g : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)

noncomputable def deviation (S : Vertices) :=
  observe k p c (fun s X ↦ flag (atypical k S.card (hitCount k S s (g X))))

theorem deviation_split (A B : Vertices) (hd : Disjoint A B) (ha : 0 < A.card) (hb : 0 < B.card) :
    deviation k p c g (A ∪ B) ≤
      (extreme k p c g A false + extreme k p c g A true) +
      (extreme k p c g B false + extreme k p c g B true) := by
  simp only [deviation,extreme,observe,← Finset.expect_add_distrib,Bool.xor_false,Bool.xor_true]
  exact Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun _ _ ↦
    Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
      split_atypical k A B hd ha hb s _

theorem overlap_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (c : Edge i → ZMod (radixSize i))
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (J.eval i)) →
        8 * Amplify.dim i ≤ p.left.card → ∀ S : Finset (Fin (dimension i)), 2 ≤ S.card → deviation i p c g S ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := exterior_tail hl J
  have ht := negligible_ofReal_add hε hε
  refine ⟨_,negligible_ofReal_add ht ht,?_⟩
  filter_upwards [h] with i hi'
  intro a z B hg hp S hs
  obtain ⟨U,V,rfl,hd,hu,hv,he,hf⟩ := partition i a hp S hs
  have hx := hi' a z B hg U he hu
  have hy := hi' a z B hg V hf hv
  exact (deviation_split i a z B U V hd hu hv).trans
    (add_le_add (add_le_add (hx _) (hx _)) (add_le_add (hy _) (hy _)))

theorem ample : ∀ᶠ i in atTop, ∃ p : Pairing i, 8 * Amplify.dim i ≤ p.left.card := by
  filter_upwards [Amplify.sparse 17] with i hi'
  obtain ⟨a,ha,_⟩ := Blur.Binary.Paired.select i Finset.univ (fun _ ↦ (0 : Fin 1))
    (8 * Amplify.dim i) (by
      have hd := Blur.Binary.dim_lower i
      rw [Finset.card_univ,Fintype.card_fin]
      omega)
  exact ⟨a,ha.ge⟩

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
