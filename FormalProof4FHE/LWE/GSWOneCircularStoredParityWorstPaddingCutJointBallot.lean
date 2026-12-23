import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointNecessity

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

/-! # A single integer threshold for the three empirical scores -/
variable {l : ℕ}

def ballot (a b x : Fin l → Bool) (j : Bool × Bool × Fin l) :=
  if j.1 then x j.2.2 else if j.2.1 then !(a j.2.2) else !(b j.2.2)

def tally (a b x : Fin l → Bool) :=
  ∑ j, if ballot a b x j then (1:ℕ) else 0

theorem compare_tally [NeZero l] (a b x : Fin l → Bool) :
    ((𝔼 i, flag (a i = true)) + (𝔼 i, flag (b i = true)) <
      2 * (𝔼 i, flag (x i = true))) ↔ 2*l+1 ≤ tally a b x := by
  have hc (u : Fin l → Bool) :
      (∑ i, flag ((!u i) = true)) = l - ∑ i, flag (u i = true) := by
    have he (i) : flag ((!u i) = true) = 1 - flag (u i = true) := by
      cases u i <;> simp [flag]
    simp only [he,Finset.sum_sub_distrib]
    simp
  have ht : (tally a b x : ℝ) =
      2 * (∑ i, flag (x i = true)) + ((l:ℝ) - ∑ i, flag (a i = true)) +
      ((l:ℝ) - ∑ i, flag (b i = true)) := by
    have he (u : Bool) : ((↑(if u then (1:ℕ) else 0)) : ℝ) = flag (u = true) := by
      cases u <;> simp [flag]
    rw [tally,Nat.cast_sum]
    simp only [he,Fintype.sum_prod_type,Fintype.sum_bool,ballot,
      ite_true,Bool.false_eq_true,ite_false,hc]
    ring
  rw [Nat.succ_le_iff,← Nat.cast_lt (α := ℝ),Nat.cast_mul,Nat.cast_ofNat,ht]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← add_div,← mul_div_assoc]
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast NeZero.pos l)]
  constructor <;> intro h <;> linarith

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
