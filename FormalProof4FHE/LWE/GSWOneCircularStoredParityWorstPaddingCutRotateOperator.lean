import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltyPublic

/-! # A signed translation controlled by a subgroup average -/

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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype H]

noncomputable def project (a : H →+ G) (f : G → ℝ) (x : G) :=
  𝔼 t : H, f (x + a t)

noncomputable def move (a : H →+ G) (z : G) (f : G → ℝ) (x : G) :=
  project a f x + (f (x + z) - project a f (x + z))

theorem project_shift (a : H →+ G) (f : G → ℝ) (x : G) (t : H) :
    project a f (x + a t) = project a f x := by
  unfold project
  apply Fintype.expect_equiv (Equiv.addLeft t)
  intro b
  simp [add_assoc]

theorem project_twice (a : H →+ G) (f : G → ℝ) (x : G) :
    project a (project a f) x = project a f x := by
  unfold project at *
  have h (t : H) : (𝔼 b : H, f (x + a t + a b)) = 𝔼 b : H, f (x + a b) :=
    project_shift a f x t
  simp_rw [h]
  rw [Finset.expect_const Finset.univ_nonempty]

variable [Fintype G]

theorem shifted_mean (f : G → ℝ) (z : G) : (𝔼 x, f (x + z)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ ↦ rfl)

theorem project_mean (a : H →+ G) (f : G → ℝ) : (𝔼 x, project a f x) = 𝔼 x, f x := by
  unfold project
  rw [Finset.expect_comm]
  simp_rw [shifted_mean f]
  rw [Finset.expect_const Finset.univ_nonempty]

theorem move_mean (a : H →+ G) (z : G) (f : G → ℝ) : (𝔼 x, move a z f x) = 𝔼 x, f x := by
  simp only [move,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    shifted_mean f,shifted_mean (project a f)]
  ring

end Rotation

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
