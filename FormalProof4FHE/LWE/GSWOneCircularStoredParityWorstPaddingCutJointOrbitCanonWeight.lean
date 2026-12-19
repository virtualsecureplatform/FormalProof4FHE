import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonPlacement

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
local notation "Perms" => Equiv.Perm (Fin N)

def pairs (n : ℕ) : ℝ := (↑(n*(n-1) : ℕ) : ℝ)
def widthOfRegion := 16 * Amplify.dim k + 1

noncomputable def loadOn (w : Edge k → ℝ) (V : Vertices) :=
  ∑ j, w j * flag (j.val ∈ V.offDiag)

theorem mean_load (U : Vertices) (w : Edge k → ℝ) :
    pairs N * (𝔼 σ : Perms, loadOn k w (region k U σ)) =
      pairs U.card * ∑ j, w j := by
  unfold loadOn
  rw [Finset.expect_sum_comm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_expect,mul_left_comm]
  have he : pairs N * (𝔼 σ : Perms, flag (j.val ∈ (region k U σ).offDiag)) = pairs U.card :=
    touched k U j.val.1 j.val.2 (ne_of_lt j.property)
  rw [he,mul_comm]

def Supported (V : Vertices) (a : Offset) :=
  ∀ j : Edge k, j.val ∉ V.offDiag → a j = 0

theorem supported_shift (p : Pairing k) (V : Vertices) (hz : zone k p ⊆ V) (r : Tape) :
    Supported k V (shift k p (draw k r) + 0) := by
  rw [add_zero]
  intro j hj
  unfold shift
  by_cases h : j.val.1 ∈ zone k p
  · have hn : j.val.2 ∉ zone k p := fun ht ↦ hj
      (Finset.mem_offDiag.mpr ⟨hz h,hz ht,ne_of_lt j.property⟩)
    rw [transpose]
    exact outside k p _ _ _ hn
  exact outside k p _ _ _ h

theorem choose_packing (U : Vertices) (hu : U.card = widthOfRegion k) (σ : Perms) :
    ∃ p : Pairing k, 8 * Amplify.dim k ≤ p.left.card ∧ zone k p ⊆ region k U σ := by
  obtain ⟨a,ha,_,hs,_⟩ := Blur.Binary.Paired.select k (region k U σ) (fun _ ↦ (0 : Fin 1))
    (8 * Amplify.dim k) (by rw [region_card,hu,widthOfRegion]; omega)
  exact ⟨a,ha.ge,hs⟩

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
