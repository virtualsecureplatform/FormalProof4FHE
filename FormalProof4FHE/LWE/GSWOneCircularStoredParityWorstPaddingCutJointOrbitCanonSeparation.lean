import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonAdvice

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
def Separated (P Q R : Polynomial ℕ) (d : ℕ) :=
  ∃ G : (Tr) → Secret k,
    (∀ o, Builds Src {fun X ↦ G X o} (P.eval k)) ∧
    1 < ((lossFactor.eval k : ℕ):ℝ) * win k G ∧
    ∀ B : Fin (R.eval k) → (Tr) → Secret k,
      (∀ j o, Builds Src {fun X ↦ B j X o} (Q.eval k)) →
      ∀ p : Pairing k, 4 * Amplify.dim k ≤ p.left.card →
        ∀ c, (((R.eval k : ℕ):ℝ)+1) * advised k B d p c < win k G

attribute [local irreducible] win advised SliceScore.densityLoss

theorem separation (hl : Hard dimension) (hn : ¬Circular) :
    ∃ P : Polynomial ℕ, ∀ (Q R : Polynomial ℕ) (d : ℕ),
      ∃ᶠ i in atTop, Separated i P Q R d := by
  obtain ⟨J,hJ⟩ := compiled_failure hl hn
  refine ⟨price J,?_⟩
  intro Q R d
  obtain ⟨ε,hε,h⟩ := advised_bound hl Q R d
  have hs := eventually_small (scaled (lossFactor*(R+1)) hε)
  refine (hJ.and_eventually (h.and hs)).mono ?_
  rintro i ⟨⟨_,_,_,_,G,hg,hw⟩,hb,ht⟩
  refine ⟨G,hg,hw,?_⟩
  intro B hu p hp c
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one] at ht
  rw [mul_assoc] at ht
  have he := mul_le_mul_of_nonneg_left (hb B hu p hp c) (show 0 ≤ (((R.eval i : ℕ):ℝ)+1) by positivity)
  exact he.trans_lt (lt_of_mul_lt_mul_left (ht.trans hw) (by positivity))

theorem circular_of_approximation (hl : Hard dimension)
    (h : ∀ P : Polynomial ℕ, ∃ (Q R : Polynomial ℕ) (d : ℕ),
      ∀ᶠ i in atTop, ¬ Separated i P Q R d) : Circular := by
  by_contra hn
  obtain ⟨P,hP⟩ := separation hl hn
  obtain ⟨Q,R,d,hr⟩ := h P
  exact hP Q R d hr

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
