import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonCondition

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
def Discord (M P Q R : Polynomial ℕ) :=
  ∃ H : AddSubgroup (Offset), M.eval k < Fintype.card H ∧ Thin k H (((R.eval k : ℕ):ℝ)+1) ∧
    Escapes k H ∧ (∃ p : Pairing k, 8 * Amplify.dim k ≤ p.left.card) ∧
    ∃ G : (Tr) → Secret k,
      (∀ o, Builds Src {fun X ↦ G X o} (P.eval k)) ∧
      (∀ X, ∀ a ∈ H, G (upperTranslate k X a) = G X) ∧
      1 < ((lossFactor.eval k : ℕ):ℝ) * win k G ∧
      ∀ (p : Pairing k) (c : Offset), 8 * Amplify.dim k ≤ p.left.card →
        ∀ B : Fin (R.eval k) → (Tr) → Secret k,
          (∀ j o, Builds Src {fun X ↦ B j X o} (Q.eval k)) →
          ∀ S : Fin (R.eval k) → Finset (Fin N), (∀ j, 2 ≤ (S j).card) →
            conditionalRate k p c G B S < 1 / (((R.eval k : ℕ):ℝ)+1)

attribute [local irreducible] win conditionalRate

theorem discord_failure (hl : Hard dimension) (hn : ¬Circular) (M : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ Q R : Polynomial ℕ, ∃ᶠ i in atTop, Discord i M P Q R := by
  obtain ⟨P,hP⟩ := failure hl hn M
  refine ⟨P,?_⟩
  intro Q R
  obtain ⟨ε,hε,h⟩ := menu_bound hl Q R
  have ht := eventually_small (scaled (lossFactor*(R+1)) hε)
  refine ((hP R).and_eventually (ample.and (h.and ht))).mono ?_
  rintro i ⟨⟨H,hm,hs,he,hK⟩,ha,hb,ht'⟩
  obtain ⟨G,hg,hi',hw⟩ := hK H le_rfl
  have hw' : 1 < ((lossFactor.eval i : ℕ):ℝ) * win i G := by
    rw [mul_assoc] at hw
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hw :
      (Fintype.card H : ℝ) * 1 < _) (by positivity)
  refine ⟨H,hm,hs,he,ha,G,hg,hi',hw',?_⟩
  intro p c hp B hu S hS
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one] at ht'
  exact small_rate i p c G B S _ _ _ (by positivity) (by positivity) hw' ht' (hb p c B hu hp S hS)

theorem circular_of_discord_bound (hl : Hard dimension) (M : Polynomial ℕ)
    (h : ∀ P : Polynomial ℕ, ∃ Q R : Polynomial ℕ, ∀ᶠ i in atTop, ¬ Discord i M P Q R) :
    Circular := by
  by_contra hn
  obtain ⟨P,hP⟩ := discord_failure hl hn M
  obtain ⟨Q,R,hr⟩ := h P
  exact hP Q R hr

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
