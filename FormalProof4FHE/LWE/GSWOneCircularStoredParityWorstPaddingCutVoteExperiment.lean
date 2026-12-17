import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLocalSecurity

/-! # Couple two trials by shifting only the high bodies -/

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
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
namespace Blur


noncomputable def bodyPlan (u : ℕ) (z : Delta) : LowPlan k u :=
  fun _ l ↦ (0,z l)

noncomputable def bodyAdd (z : Delta) (X : PairRows) : PairRows :=
  (X.1,fun l ↦ ((X.2 l).1,(X.2 l).2 + z l))

omit [NeZero u] in
theorem respond_body (z : Delta) (s : Secret k) (X : PairRows) :
    respond k (bodyPlan k u z) s X = bodyAdd k z X := by
  simp [respond,planValue,bodyPlan,bodyAdd]

noncomputable def trial (z : Delta) (F : Input) :=
  𝔼 A : ShortMasks k (carryMod k) × High, 𝔼 s : Secret k,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      F s (respond k (bodyPlan k (carryMod k) z) s
        (deletePair k s (coarseView k (coarseUnit k) A s (integerBox k (rootRadius k) x))))

noncomputable def target (f : (Tr) → Bool) (s : Secret k) (X : Tr) :=
  flag (candidateTest k f s X = true)

theorem trial_eq (z : Delta) (f : (Tr) → Bool) :
    trial k z (target k f) =
      𝔼 A : ShortMasks k (carryMod k) × High, 𝔼 s : Secret k,
        𝔼 x : Edge k → Fin (2*rootRadius k+1),
        flag (f (bodyAdd k z (coarseView k (coarseUnit k) A s
          (integerBox k (rootRadius k) x))) = true) := by
  unfold trial
  rw [Finset.expect_comm,Finset.expect_comm
    (s := (Finset.univ : Finset (ShortMasks k (carryMod k) × High)))]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm,Finset.expect_comm
    (s := (Finset.univ : Finset (ShortMasks k (carryMod k) × High)))]
  apply Finset.expect_congr rfl
  intro x _
  have hh := full_mean k (fun X ↦ f (bodyAdd k z X)) s (coarseUnit k)
    (integerBox k (rootRadius k) x)
  rw [hh]
  apply Finset.expect_congr rfl
  intro A _
  simp [target,candidateTest,respond,bodyPlan,bodyAdd,planValue,move]

theorem trial_zero (f : (Tr) → Bool) :
    trial k 0 (target k f) = 1 - genuineReject k f (coarseUnit k) (rootRadius k) := by
  rw [trial_eq,← rotated_reject k f (coarseUnit k) (rootRadius k),
    add_sub_cancel_left,base_rotated]
  have h (X : Tr) : bodyAdd k 0 X = X := by simp [bodyAdd]
  simp only [h]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
