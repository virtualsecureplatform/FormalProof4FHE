import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonTransfer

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
def Family (M P L R : Polynomial ℕ) :=
  ∃ H : AddSubgroup (Offset), M.eval k < Fintype.card H ∧ Thin k H (((R.eval k : ℕ):ℝ)+1) ∧ Escapes k H ∧
    ∀ K : AddSubgroup (Offset), H ≤ K →
      ∃ B : (Tr) → Secret k, (∀ i, Builds Src {fun X ↦ B X i} (P.eval k)) ∧
        (∀ X, ∀ a ∈ K, B (upperTranslate k X a) = B X) ∧
        (Fintype.card H : ℝ) < (Fintype.card K : ℝ) * ((L.eval k : ℕ):ℝ) * win k B

attribute [local irreducible] avg shifted win SliceScore.densityLoss

theorem extract (hk : 1 ≤ k) (hp : ∃ p : Pairing k, 4 * Amplify.dim k ≤ p.left.card)
    (M J R : Polynomial ℕ) (f : (Tr) → Bool) (ho : Robust k J R M f) :
    Family k M (budgetOf (price J)) lossFactor R := by
  obtain ⟨_,H,_,_,hm,_,_,ht,he,hw⟩ := ho
  obtain ⟨p,hp⟩ := hp
  obtain ⟨j,_,_,i,_,hb⟩ := he p p.left (Finset.Subset.refl _) hp
  obtain ⟨z,g,_,hg,hs,_⟩ := (hw _ hb).1
  refine ⟨H,hm,ht,he,?_⟩
  intro K hK
  obtain ⟨B,⟨hc,hi',_,hr⟩,_⟩ := transfer k H K _ hk _ hg hs
  refine ⟨B,hc,hi',?_⟩
  have ha (h : H) : shifted k B (h.val+0) = win k B := by
    simp only [shifted,add_zero,hi' _ _ (hK h.property)]
  simpa only [sup_of_le_right hK,avg,ha,Finset.expect_const,Finset.univ_nonempty] using hr

theorem failure (hl : Hard dimension) (hn : ¬Circular) (M : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ R : Polynomial ℕ, ∃ᶠ i in atTop, Family i M P lossFactor R := by
  obtain ⟨J,hJ⟩ := robust_failure hl hn M
  refine ⟨budgetOf (price J),fun R ↦ ((hJ R).and_eventually
    ((Filter.eventually_ge_atTop 1).and Fiber.available)).mono ?_⟩
  rintro i ⟨⟨f,_,_,ho⟩,hk,hp⟩
  exact extract i hk hp M J R f ho

theorem circular_of_family_bound (hl : Hard dimension) (M : Polynomial ℕ)
    (h : ∀ P : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop, ¬ Family i M P lossFactor R) :
    Circular := by
  by_contra hn
  obtain ⟨P,hP⟩ := failure hl hn M
  obtain ⟨R,hR⟩ := h P
  exact hP R hR

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
