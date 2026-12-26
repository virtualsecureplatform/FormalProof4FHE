import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonBurden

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
def CostFamily (M P R : Polynomial ℕ) :=
  64*(k+1) ≤ N ∧
  ∃ H : AddSubgroup (Offset), M.eval k < Fintype.card H ∧ Thin k H (((R.eval k : ℕ):ℝ)+1) ∧
    Escapes k H ∧ ∀ K : AddSubgroup (Offset), H ≤ K →
      ∃ G : (Tr) → Secret k, (∀ o, Builds Src {fun X ↦ G X o} (P.eval k)) ∧
        (∀ X, ∀ a ∈ K, G (upperTranslate k X a) = G X) ∧
        (Fintype.card H : ℝ) < (Fintype.card K : ℝ) * ((lossFactor.eval k : ℕ):ℝ) * win k G ∧
        (Fintype.card K ≤ Fintype.card H * (R.eval k + 1) →
          ∀ S : Vertices, 64*(k+1) ≤ S.card →
            (Fintype.card H : ℝ) < 2 * (Fintype.card K : ℝ) *
              ((lossFactor.eval k : ℕ):ℝ) * costlyWin k G S)

attribute [local irreducible] win cheapSuccess costlyWin

theorem cost_failure (hl : Hard dimension) (hn : ¬Circular) (M : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ R : Polynomial ℕ, ∃ᶠ i in atTop, CostFamily i M P R := by
  obtain ⟨P,hP⟩ := failure hl hn M
  obtain ⟨ε,hε,h⟩ := cheap_bound hl P
  refine ⟨P,?_⟩
  intro R
  have ht := eventually_small (scaled (2*(R+1)*lossFactor) hε)
  refine ((hP R).and_eventually ((Amplify.sparse 32).and (h.and ht))).mono ?_
  rintro i ⟨⟨H,hm,hs,he,hK⟩,ha,hb,ht'⟩
  have hd := Blur.Binary.dim_lower i
  refine ⟨by omega,H,hm,hs,he,?_⟩
  intro K hk
  obtain ⟨G,hg,hi',hw⟩ := hK K hk
  refine ⟨G,hg,hi',hw,?_⟩
  intro hc S hv
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at ht'
  exact high_cost i G S (by positivity) (by positivity) (by positivity) hw
    (by exact_mod_cast hc) ht' (hb G hg S (by omega)) hv

theorem circular_of_cost_bound (hl : Hard dimension) (M : Polynomial ℕ)
    (h : ∀ P : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop, ¬ CostFamily i M P R) :
    Circular := by
  by_contra hn
  obtain ⟨P,hP⟩ := cost_failure hl hn M
  obtain ⟨R,hr⟩ := h P
  exact hP R hr

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
