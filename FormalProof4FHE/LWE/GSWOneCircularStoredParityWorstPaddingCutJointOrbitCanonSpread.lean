import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonBall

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
theorem balls_small (hl : Hard dimension) (P R : Polynomial ℕ) (d : ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ G X o} (P.eval i)) →
        ∀ p : Pairing i, 4 * Amplify.dim i ≤ p.left.card → ∀ c (S : Finset (Secret i)),
          S.card ≤ R.eval i → variation i G p c (balls i d S) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := variation_bound hl P
  have hm : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using hε
  refine ⟨_,scaled (R*(size+1)^d) hm,?_⟩
  filter_upwards [h] with i hi'
  intro G hg p hp c S hs
  refine (hi' G hg p hp c _).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by positivity)) ?_
  apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,size_eq]
  exact_mod_cast (balls_bound i d S).trans (Nat.mul_le_mul_right _ hs)

def Spread (G : (Tr) → Secret k) (R : Polynomial ℕ) (d : ℕ) :=
  ∀ p : Pairing k, 4 * Amplify.dim k ≤ p.left.card → ∀ c (S : Finset (Secret k)),
    S.card ≤ R.eval k → (((R.eval k : ℕ):ℝ)+1) * variation k G p c (balls k d S) < win k G

theorem ratio {x y r l w e v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hl : 0 ≤ l) (ht : y ≤ x*r)
    (hw : x < y*l*w) (he : r*l*r*e < 1) (hv : v ≤ e) : r*v < w := by
  by_contra! hn
  have hh := hw.trans_le (mul_le_mul_of_nonneg_left (hn.trans
    (mul_le_mul_of_nonneg_left hv hr.le)) (mul_nonneg hy.le hl))
  have hw' : 0 < w := pos_of_mul_pos_right (hx.trans hw) (mul_nonneg hy.le hl)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hl)
    (hw'.le.trans (hn.trans (mul_le_mul_of_nonneg_left hv hr.le)))
  have hh' := hh.trans_le hp
  have he' := mul_lt_mul_of_pos_left he hx
  linarith only [hh',he']

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
