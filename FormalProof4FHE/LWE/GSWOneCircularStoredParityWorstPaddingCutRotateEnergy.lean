import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateOperator

/-! # Exact preservation of uniform mean square -/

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


local notation "High" => ShortMasks k D
local notation "Scores" => (PairRows) → ℝ


namespace Rotation

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype H] [Fintype G]

theorem orthogonal (a : H →+ G) (f g : G → ℝ) (z : G) :
    (𝔼 x, project a f x * (g (x + z) - project a g (x + z))) = 0 := by
  let F := fun x ↦ project a f x * (g (x + z) - project a g (x + z))
  have h (x : G) : project a F x = 0 := by
    change (𝔼 t : H, F (x + a t)) = 0
    simp only [F,project_shift,add_right_comm x _ z,← Finset.mul_expect,
      Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
    change project a f x * (project a g (x+z) - project a g (x+z)) = 0
    ring
  change (𝔼 x, F x) = 0
  rw [← project_mean a F]
  simp only [h,Finset.expect_const Finset.univ_nonempty]

theorem move_split (a : H →+ G) (z : G) (f : G → ℝ) :
    (𝔼 x, (move a z f x)^2) =
      (𝔼 x, (project a f x)^2) + (𝔼 x, (f x - project a f x)^2) := by
  have h := shifted_mean (fun x ↦ (f x - project a f x)^2) z
  simp only [move,add_sq,Finset.expect_add_distrib,mul_assoc,← Finset.mul_expect,
    orthogonal,h,mul_zero,add_zero]

theorem move_square (a : H →+ G) (z : G) (f : G → ℝ) :
    (𝔼 x, (move a z f x)^2) = 𝔼 x, (f x)^2 := by
  rw [move_split,← move_split a 0 f]
  simp [move]

end Rotation

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
