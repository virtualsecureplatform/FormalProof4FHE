import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleProfile

/-! # Uniform-secret comparison with arbitrary circuits indexed by the disclosed sums -/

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

variable (p : Pairing k)

noncomputable def rate (c : Offset) (F : (Fin N → ℕ) → (PairRows) → Bool) (d b : ℕ) :=
  𝔼 s, probe k p c (F (profile k p s)) d b s

noncomputable def ideal (F : (Fin N → ℕ) → (PairRows) → Bool) :=
  𝔼 s, density (F (profile k p s))

theorem bound (hp : 4 * Amplify.dim k ≤ p.left.card)
    (c : Offset) (F : (Fin N → ℕ) → (PairRows) → Bool) (d b : ℕ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ (a : Pairing k) (v : Secret k), a.left.card = Amplify.dim k → Fiber.mixed k a v →
      ∀ (z : Fin N → ℕ) (Y : Rows),
        Fiber.coarse k a v (fun _ ↦ Y) (F z) d b ≤ density (F z) + ε) :
    rate k p c F d b ≤ ideal k p F + (ε + Real.exp (-(k+1:ℝ))) := by
  let g := fun s ↦ 1 + density (F (profile k p s)) - probe k p c (F (profile k p s)) d b s
  have hg (s : Secret k) : 0 ≤ g s := by
    have hd : 0 ≤ density (F (profile k p s)) := by
      unfold density
      apply Finset.expect_nonneg
      intro X _
      unfold flag
      split <;> norm_num
    exact sub_nonneg.mpr ((probe_le k p c _ d b s).trans (le_add_of_nonneg_right hd))
  have hb := Fiber.average k p hp g hg (1-ε) (by linarith) (by
    intro a v ha hl he hv
    let z := profile k p (Fiber.orient k a v v)
    have hh := conditional k p a hl he v hv c (F z) d b _ (h a v ha hv z)
    have eq (s : Secret k) : profile k p (Fiber.orient k a v s) = z :=
      invariant k p a hl he v hv s v
    simp only [g,eq,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
    linarith only [hh])
  simp only [g,Finset.expect_sub_distrib,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] at hb
  unfold rate ideal
  linarith only [hb]

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
