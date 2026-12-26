import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitEscape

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

variable (H : AddSubgroup (Edge k → ZMod (radixSize k)))
variable (v : Edge k → ZMod (radixSize k)) (f : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Bool)

def Works (J : Polynomial ℕ) (hv : boundary k H v) :=
  ∃ z : Seeds k (widthOfList k), ∃ g,
    let G := readers k (widthOfList k) v 0 z.1 f z.2
    Builds Src (wires k G) ((price J).eval k) ∧
    (∀ i, Builds Src {fun X ↦ G g X i} ((price J).eval k)) ∧
    1 < ((lossFactor.eval k : ℕ):ℝ) * avg H (shifted k (G g)) 0 ∧
    1 < 2 * ((lossFactor.eval k : ℕ):ℝ) * avg (extend H v hv.2) (shifted k (G g)) 0

attribute [local irreducible] avg value shifted

theorem compiled (hk : 1 ≤ k) (J : Polynomial ℕ) (hf : Builds Src {f} (J.eval k))
    (hs : Sharp H (value k f (coarseUnit k) (rootRadius k)) (bits k))
    (hv : boundary k H v) :
    Works k H v f J hv := by
  obtain ⟨z,g,hg⟩ := hidden k H v f hs hv.1 hv.2
  let G := readers k (widthOfList k) v 0 z.1 f z.2
  have hw := compile_list k hk J f hf (widthOfList k)
    (length_le k (N*N) le_rfl) v 0 z.1 z.2
  refine ⟨z,g,hw,?_,hg,?_⟩
  · intro i
    exact hw.series (Builds.wires (Set.singleton_subset_iff.mpr ⟨(g,i),rfl⟩))
  rw [mul_comm 2, mul_assoc, (double H (shifted k (G g)) v hv.2 hv.1).2]
  refine lt_of_lt_of_le hg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (by positivity))
  unfold avg shifted win
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
