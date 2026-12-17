import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleTable

/-! # Comparison conditional on the exterior and paired orientations -/

open OracleComp Matrix Filter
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

variable (p a : Pairing k)

noncomputable def probe (c : Offset) (f : (PairRows) → Bool) (d b : ℕ) (s : Secret k) :=
  𝔼 r : Tape, 𝔼 A : PairMasks, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (upperTranslate k (coarseView k d A s (integerBox k b x))
      (shift k p (draw k r) + c)) = true)

theorem conditional (hl : a.left ⊆ p.left) (he : a.next = p.next)
    (v : Secret k) (hv : Fiber.mixed k a v) (c : Offset)
    (f : (PairRows) → Bool) (d b : ℕ) (y : ℝ)
    (h : ∀ Y : Rows, Fiber.coarse k a v (fun _ ↦ Y) f d b ≤ y) :
    (𝔼 s, probe k p c f d b (Fiber.orient k a v s)) ≤ y := by
  let g := fun r : Tape ↦ 𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    let t := Fiber.orient k a v s
    flag (f (upperTranslate k (coarseView k d A t (integerBox k b x))
      (shift k p (draw k (rotateTape k t r)) + c)) = true)
  refine le_trans (b := 𝔼 r, g r) ?_ ?_
  · apply le_of_eq
    symm
    unfold g
    conv_lhs => arg 2; ext r; rw [Finset.expect_comm]
    conv_lhs => rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro s _
    exact Fintype.expect_equiv
      (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injective k (Fiber.orient k a v s))))
      _ _ (fun _ ↦ rfl)
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  obtain ⟨Y,hy⟩ := model k (u := u) p a hl he v hv r c
  simpa only [g,hy,Fiber.coarse] using h Y

theorem probe_le (c : Offset) (f : (PairRows) → Bool) (d b : ℕ) (s : Secret k) :
    probe k p c f d b s ≤ 1 := by
  unfold probe
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  apply Finset.expect_le Finset.univ_nonempty
  intro A _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  unfold flag
  split <;> norm_num

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
