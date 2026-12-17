import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleReadout

/-! # A nontrivial query direction in every large block -/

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

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

theorem unused_cell (p : Pairing k) (j : Index) (h : ¬ j.1 < j.2) (z : Z) :
    pulse k p j z = 0 := by
  have he (x y : Fin N) (hn : x ≠ y) : (min x y,max x y) ≠ j := by
    intro heq
    apply h
    rw [← heq]
    rcases lt_or_gt_of_ne hn with ht|ht
    · simpa [min_eq_left ht.le,max_eq_right ht.le] using ht
    simpa [min_eq_right ht.le,max_eq_left ht.le] using ht
  funext l
  simp only [pulse,shift,lift,Pi.zero_apply]
  split
  · rfl
  next hn => rw [Pi.single_eq_of_ne (he _ _ hn),mul_zero]

theorem block (hk : 1 ≤ k) (J : Polynomial ℕ) (f : (Tr) → Bool)
    (hf : Builds Src {f} (J.eval k)) (p : Pairing k) (d b : ℕ) (L S : Cells)
    (h : sensitive k p f d b L S) (B : Vertices)
    (hl : B ×ˢ B ⊆ L) (hs : ¬ B ×ˢ B ⊆ S) :
    ∃ j ∈ B ×ˢ B, j.1 < j.2 ∧ j ∉ S ∧ ∃ c : Offset, ∀ i : Fin N, ∃ a : Bool,
      let g := readout k f c (pulse k p j 1) i a
      Builds Src {g} ((planBudget 0+J+1).eval k) ∧
      1/2 + (1 / (limit L.card : ℝ))/2 < success k g d b i := by
  obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp hs
  refine ⟨j,hj,?_,hn,predict k hk J f hf p d b L S h j (hl hj) hn⟩
  by_contra he
  obtain ⟨t,_,_,hd⟩ := h j (hl hj) hn
  simp only [curve,unused_cell k p j he,sub_self] at hd
  exact (not_lt_of_ge (by positivity : (0:ℝ) ≤ 1 / (limit L.card : ℝ))) hd

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
