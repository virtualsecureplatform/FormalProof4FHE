import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitSpan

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

def Escapes :=
  ∀ (p : Pairing k) (B : Vertices), B ⊆ p.left → 4 * Amplify.dim k ≤ B.card →
    ∃ j ∈ B ×ˢ B, j.1 < j.2 ∧ ∃ i < upperLength k,
      boundary k H (scaledOffset k (pulse k p j 1) (2^i))

attribute [local irreducible] avg value rate

theorem escape (hk : 1 ≤ k) (d b : ℕ) (δ : ℝ)
    (ha : δ < avg H (value k f d b) 0)
    (hu : ∀ p : Pairing k, 4 * Amplify.dim k ≤ p.left.card →
      ∀ c, rate k p c (fun _ ↦ f) d b ≤ δ) :
    Escapes k H := by
  intro p B hb hc
  by_contra! hn
  let q := sub k p B hb
  have hs (t : MatrixZ) : shift k q t ∈ H := by
    apply span
    intro j hj
    unfold pulse
    rw [← restrict_shift k p B hb]
    by_cases h : j ∈ B ×ˢ B
    · have he : retain k (B ×ˢ B) (Pi.single j 1) = Pi.single j 1 := by
        funext i
        by_cases hi' : i = j
        · subst i
          simp [retain,h]
        simp [retain,hi']
      rw [he]
      by_contra hx
      obtain ⟨i,hi',hu'⟩ := last_digit k H (pulse k p j 1) hk hx
      exact hn j h hj i hi' hu'
    have he : retain k (B ×ˢ B) (Pi.single j 1) = 0 := by
      funext i
      by_cases hi' : i = j
      · subst i
        simp [retain,h]
      simp [retain,hi']
    rw [he,zero]
    exact H.zero_mem
  have he (r : Tape) : (𝔼 h : H, value k f d b (shift k q (draw k r) + h.val)) =
      avg H (value k f d b) 0 := by
    rw [← invariant H (value k f d b) 0 _ (hs (draw k r)),zero_add]
    unfold avg
    exact Finset.expect_congr rfl (fun h _ ↦ congrArg (value k f d b) (add_comm _ _))
  have hx := Finset.expect_le Finset.univ_nonempty (fun (h : H) _ ↦ hu q hc h.val)
  simp only [← full] at hx
  rw [Finset.expect_comm] at hx
  simp only [he,Finset.expect_const Finset.univ_nonempty] at hx
  exact not_le.mpr ha hx

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
