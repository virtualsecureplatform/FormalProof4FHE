import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitExtension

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

variable {α : Type} [AddCommGroup α] [Fintype α]
variable (H : AddSubgroup α) (F : α → ℝ)

noncomputable def avg (x : α) := 𝔼 h : H, F (h.val+x)

theorem invariant (x z : α) (hz : z ∈ H) : avg H F (x+z) = avg H F x := by
  apply Fintype.expect_equiv (Equiv.addRight (⟨z,hz⟩ : H))
  intro h
  change F _ = F (h.val + z + x)
  rw [add_comm x z,add_assoc]

theorem double (v : α) (hd : v+v ∈ H) (hn : v ∉ H) :
    Fintype.card (extend H v hd) = 2 * Fintype.card H ∧
    2 * avg (extend H v hd) F 0 = avg H F v + avg H F 0 := by
  constructor
  · simpa only [Fintype.card_prod,Fintype.card_bool] using
      (Fintype.card_congr (paired H v hd hn)).symm
  have he : avg (extend H v hd) F 0 =
      𝔼 p : Bool × H, F (if p.1 then p.2.val + v else p.2.val) := by
    symm
    apply Fintype.expect_equiv (paired H v hd hn)
    intro p
    rw [add_zero]
    rfl
  rw [he,← Finset.univ_product_univ,Finset.expect_product,Fintype.expect_eq_sum_div_card,
    Fintype.sum_bool,Fintype.card_bool]
  simp only [avg,ite_true,Bool.false_eq_true,ite_false,add_zero,Nat.cast_ofNat]
  ring


end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
