import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonExterior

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
variable (p : Pairing k)

theorem smaller {S W : Vertices} (h : S ⊆ W) (he : Exposed k p W) : Exposed k p S := by
  obtain ⟨U,hu,hc,hd⟩ := he
  exact ⟨U,hu,hc,hd.mono_left h⟩

theorem blocks (hp : 8 * Amplify.dim k ≤ p.left.card) :
    ∃ A : Vertices, Exposed k p A ∧ Exposed k p Aᶜ := by
  obtain ⟨U,hu,he⟩ := Finset.exists_subset_card_eq (show 4 * Amplify.dim k ≤ p.left.card by omega)
  let V := p.left \ U
  have hv : V ⊆ p.left := Finset.sdiff_subset
  have hc : 4 * Amplify.dim k ≤ V.card := by
    unfold V
    rw [Finset.card_sdiff_of_subset hu]
    omega
  refine ⟨zone k (sub k p U hu),⟨V,hv,hc,?_⟩,⟨U,hu,he.ge,disjoint_compl_left⟩⟩
  apply Finset.disjoint_left.mpr
  intro i hi' hj
  exact (Finset.mem_sdiff.mp ((base_mem k p V hv i).mpr hj)).2
    ((base_mem k p U hu i).mpr hi')

theorem partition (hp : 8 * Amplify.dim k ≤ p.left.card)
    (S : Vertices) (hs : 2 ≤ S.card) :
    ∃ A B : Vertices, S = A ∪ B ∧ Disjoint A B ∧ 0 < A.card ∧ 0 < B.card ∧
      Exposed k p A ∧ Exposed k p B := by
  by_cases h : Exposed k p S
  · obtain ⟨A,ha,he⟩ := Finset.exists_subset_card_eq (show 1 ≤ S.card by omega)
    refine ⟨A,S \ A,(Finset.union_sdiff_of_subset ha).symm,Finset.disjoint_left.mpr (fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx),
      by omega,?_,smaller k p ha h,smaller k p Finset.sdiff_subset h⟩
    rw [Finset.card_sdiff_of_subset ha]
    omega
  obtain ⟨W,ht,hc⟩ := blocks k p hp
  have hl := smaller k p (Finset.inter_subset_right (s₁ := S)) ht
  have hr := smaller k p (Finset.inter_subset_right (s₁ := S)) hc
  have he : S = S ∩ W ∪ S ∩ Wᶜ := by rw [← Finset.inter_union_distrib_left]; simp
  refine ⟨_,_,he,Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    disjoint_compl_right,?_,?_,hl,hr⟩
  · by_contra! hn
    rw [Finset.card_eq_zero.mp (by omega : (S ∩ W).card = 0),Finset.empty_union] at he
    exact h (he.symm ▸ hr)
  by_contra! hn
  rw [Finset.card_eq_zero.mp (by omega : (S ∩ Wᶜ).card = 0),Finset.union_empty] at he
  exact h (he.symm ▸ hl)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
