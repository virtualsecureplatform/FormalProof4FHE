import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleAverage

/-! # Security of the balanced geometric perturbations under binary LWE -/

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

theorem upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (c : Edge i → ZMod (radixSize i))
        (F : (Fin (dimension i) → ℕ) → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        4 * Amplify.dim i ≤ p.left.card →
        (∀ z, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {F z} (J.eval i)) →
        rate i p c F (coarseUnit i) (rootRadius i) ≤ ideal i p F + ε i := by
  obtain ⟨ε,hε,h⟩ := Fiber.coarse_bound hl 0 J
  have hm : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using hε
  refine ⟨_,negligible_ofReal_add hm
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.threshold,h.mono ?_⟩
  intro i hi' p c F hp hf
  apply bound i p hp c F _ _ _ (le_max_right _ _)
  intro a v ha hv z Y
  exact (hi' a v (fun _ ↦ Y) (F z) ha (Fiber.nonzero i a v hv ha)
    (by rw [Polynomial.eval_zero]; exact flat_plan i _ _ _) (hf z)).trans
    (add_le_add le_rfl (le_max_left _ _))

theorem secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (c : Edge i → ZMod (radixSize i))
        (F : (Fin (dimension i) → ℕ) → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        4 * Amplify.dim i ≤ p.left.card →
        (∀ z, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {F z} (J.eval i)) →
        |rate i p c F (coarseUnit i) (rootRadius i) - ideal i p F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' p c F hp hf
  have ha := hi' p c F hp (fun z ↦ (hf z).budget
    (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _))
  have hn := hi' p c (fun z X ↦ !(F z X)) hp (by
    intro z
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine (hf z) (Builds.constant _ false) (fun x _ ↦ !x))
  have hh (x : Bool) : flag ((!x) = true) + flag (x = true) = 1 := by
    cases x <;> simp [flag]
  have hc : rate i p c (fun z X ↦ !(F z X)) (coarseUnit i) (rootRadius i) +
      rate i p c F (coarseUnit i) (rootRadius i) = 1 := by
    simp only [rate,probe,← Finset.expect_add_distrib,hh,Finset.expect_const Finset.univ_nonempty]
  have hd : ideal i p (fun z X ↦ !(F z X)) + ideal i p F = 1 := by
    simp only [ideal,← Finset.expect_add_distrib,density_not,Finset.expect_const Finset.univ_nonempty]
  exact abs_le.mpr ⟨by linarith only [hc,hn,hd],by linarith only [ha]⟩

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
