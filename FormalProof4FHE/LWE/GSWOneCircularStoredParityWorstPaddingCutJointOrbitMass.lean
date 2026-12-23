import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCriterion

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

noncomputable def mass (p : Pairing k) (c : Offset) :=
  𝔼 r : Tape, flag (shift k p (draw k r) - c ∈ H)

theorem mass_le (p : Pairing k) (c : Offset) (d b : ℕ) (δ : ℝ)
    (hu : ∀ x, rate k p x (fun _ ↦ f) d b ≤ δ) :
    mass k H p c * avg H (value k f d b) 0 ≤ δ := by
  let F := value k f d b
  have hx := Finset.expect_le Finset.univ_nonempty (fun (h : H) _ ↦ hu (h.val-c))
  simp only [← full] at hx
  rw [Finset.expect_comm] at hx
  unfold mass
  rw [Finset.expect_mul]
  refine le_trans (Finset.expect_le_expect ?_) hx
  intro r _
  let z := shift k p (draw k r)
  have he : (𝔼 h : H, F (z + (h.val-c))) = avg H F (0+(z-c)) := by
    apply Finset.expect_congr rfl
    intro h _
    apply congrArg
    abel
  change flag (z-c ∈ H) * avg H F 0 ≤ 𝔼 h : H, F (z+(h.val-c))
  rw [he]
  unfold flag
  split
  next h => rw [one_mul,invariant H F 0 _ h]
  rw [zero_mul]
  exact Finset.expect_nonneg fun _ _ ↦ positive k f d b _

theorem arithmetic {r a y z e : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hh : 4*r*(a+y) < 1) (he : 4*r*e < 1) (hz : 1-a-1/8 ≤ z) :
    y+e < z ∧ ∀ t, t*z ≤ y+e → r*t < 1 := by
  have ht := mul_le_mul_of_nonneg_right hr (add_nonneg ha hy)
  have hs := mul_nonneg (show 0 ≤ r by linarith) ha
  have hb : 1/2 < z := by linarith
  have hu : r*(y+e) < 1/2 := by linarith
  constructor
  · nlinarith
  intro t h
  have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ r by linarith)
  by_contra! hn
  have := mul_le_mul_of_nonneg_right hn (show 0 ≤ z by linarith)
  linarith

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
