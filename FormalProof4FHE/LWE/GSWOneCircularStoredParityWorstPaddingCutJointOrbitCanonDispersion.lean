import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonSpread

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
def Dispersed (M P R : Polynomial ℕ) (d : ℕ) :=
  ∃ H : AddSubgroup (Offset), M.eval k < Fintype.card H ∧ Thin k H (((R.eval k : ℕ):ℝ)+1) ∧ Escapes k H ∧
    ∀ K : AddSubgroup (Offset), H ≤ K →
      ∃ B : (Tr) → Secret k, (∀ i, Builds Src {fun X ↦ B X i} (P.eval k)) ∧
        (∀ X, ∀ a ∈ K, B (upperTranslate k X a) = B X) ∧
        (Fintype.card H : ℝ) < (Fintype.card K : ℝ) * ((lossFactor.eval k : ℕ):ℝ) * win k B ∧
        (Fintype.card K ≤ Fintype.card H * (R.eval k + 1) → Spread k B R d)

attribute [local irreducible] win variation

theorem dispersed_failure (hl : Hard dimension) (hn : ¬Circular) (M : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ (R : Polynomial ℕ) (d : ℕ), ∃ᶠ i in atTop, Dispersed i M P R d := by
  obtain ⟨P,hP⟩ := failure hl hn M
  refine ⟨P,?_⟩
  intro R d
  obtain ⟨ε,hε,h⟩ := balls_small hl P R d
  have hs := eventually_small (scaled ((R+1)*lossFactor*(R+1)) hε)
  refine ((hP R).and_eventually (h.and hs)).mono ?_
  rintro i ⟨⟨H,hm,ht,he,hu⟩,hb,hs'⟩
  refine ⟨H,hm,ht,he,?_⟩
  intro K hK
  obtain ⟨B,hg,hi',hw⟩ := hu K hK
  refine ⟨B,hg,hi',hw,?_⟩
  intro hk p hp c S hS
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one] at hs'
  exact ratio (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hk) hw hs' (hb B hg p hp c S hS)

theorem circular_of_dispersion_bound (hl : Hard dimension) (M : Polynomial ℕ)
    (h : ∀ P : Polynomial ℕ, ∃ (R : Polynomial ℕ) (d : ℕ), ∀ᶠ i in atTop, ¬ Dispersed i M P R d) :
    Circular := by
  by_contra hn
  obtain ⟨P,hP⟩ := dispersed_failure hl hn M
  obtain ⟨R,d,hr⟩ := h P
  exact hP R d hr

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
