import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCover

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

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))
variable (f : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Bool)

theorem cover_cost (hk : 1 ≤ k) (M J : Polynomial ℕ)
    (hm : Fintype.card K ≤ M.eval k) (hf : Builds Src {f} (J.eval k)) :
    Builds Src {cover k K f} ((anyBudget M (planBudget 0+J)).eval k) := by
  obtain ⟨a,ha⟩ := enumeration k K hm
  rw [cover_eq k K f a ha]
  apply any_gates
  intro i
  have he : (fun X : Tr ↦ f (upperTranslate k X (a i).val)) =
      f ∘ slide k (fun j ↦ ((a i).val j).val) := by
    funext X
    simp [slide,changeUpper,offsetTable,upperTranslate]
  rw [he]
  exact slide_gates k hk J f hf _

theorem cover_loss (hm : Fintype.card K ≤ m) (hp : 1 ≤ m) :
    SliceScore.densityLoss k (cover k K f) ≤ (m:ℝ) * SliceScore.densityLoss k f := by
  have hd : density (cover k K f) ≤ (m:ℝ) * density f := by
    obtain ⟨a,ha⟩ := enumeration k K hm
    rw [cover_eq k K f a ha]
    apply any_density
    intro i
    exact le_of_eq (Fintype.expect_equiv (permute k (a i).val) _ _ (fun _ ↦ rfl))
  unfold SliceScore.densityLoss
  rw [mul_add]
  refine add_le_add (le_trans ?_ (le_mul_of_one_le_left ?_ (by exact_mod_cast hp))) hd
  · unfold genuineReject
    apply Finset.expect_le_expect
    intro A _
    apply Finset.expect_le_expect
    intro s _
    apply Finset.expect_le_expect
    intro x _
    unfold flag
    split
    next h =>
      split
      · exact le_rfl
      next hn => exact False.elim (by simpa [h] using accept_cover k K f _ (Bool.eq_true_of_not_eq_false hn))
    split <;> norm_num
  unfold genuineReject
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
