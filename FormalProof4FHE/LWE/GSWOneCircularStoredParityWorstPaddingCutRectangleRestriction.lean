import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleCells

/-! # Selecting all four-cycle shifts within a subpacking -/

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

variable (p : Pairing k)

theorem sorted_mem (B : Vertices) (i j : Fin N) :
    (min i j,max i j) ∈ B ×ˢ B ↔ i ∈ B ∧ j ∈ B := by
  rcases le_total i j with he|he
  · simp [min_eq_left he,max_eq_right he]
  simp [min_eq_right he,max_eq_left he,and_comm]

theorem restrict_lift (B : Vertices) (h : B ⊆ p.left) (t : MatrixZ) (i j : Fin N) :
    lift k p (retain k (B ×ˢ B) t) i j = lift k (sub k p B h) t i j := by
  by_cases hi' : base k p i ∈ B
  · by_cases hj : base k p j ∈ B
    · obtain ⟨bi,si⟩ := sub_eq k p B h i hi'
      obtain ⟨bj,sj⟩ := sub_eq k p B h j hj
      simp only [lift,bi,bj,si,sj,retain,ite_eq_left ((sorted_mem k B _ _).mpr ⟨hi',hj⟩)]
    rw [transpose k (sub k p B h),outside k (sub k p B h) t _ _ (mt (base_mem k p B h j).mpr hj)]
    simp only [lift,retain,sorted_mem,hj,and_false,ite_false,mul_zero,ite_self]
  rw [outside k (sub k p B h) t _ _ (mt (base_mem k p B h i).mpr hi')]
  simp only [lift,retain,sorted_mem,hi',false_and,ite_false,mul_zero,ite_self]

theorem restrict_shift (B : Vertices) (h : B ⊆ p.left) (t : MatrixZ) :
    shift k p (retain k (B ×ˢ B) t) = shift k (sub k p B h) t := by
  funext j
  exact restrict_lift k p B h t _ _

theorem add (x y : MatrixZ) : shift k p (x + y) = shift k p x + shift k p y := by
  funext j
  simp only [shift,lift,Pi.add_apply]
  split <;> simp [mul_add]

theorem zero : shift k p 0 = 0 := by
  funext j
  simp [shift,lift]

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
