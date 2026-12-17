import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPreferPanel

/-! # A lower bound on one output error using only a public margin -/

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


noncomputable def bitLoss (o : Fin N) (f : (Tr) → Bool) :=
  actual k (fun s Y ↦ flag (f Y ≠ s o))

def SupportsBit (p : Panel k n) (π : Equiv.Perm (Secret k))
    (o : Fin N) (f : (Tr) → Bool) (M : (Tr) → ℝ) :=
  Permitted k p π ∧ (∀ Y, M Y ≤ 1) ∧
    ∀ t Y, f Y = t o → M Y ≤ advantage k p π t Y

theorem margin_cost (p : Panel k n) (π : Equiv.Perm (Secret k))
    (o : Fin N) (f : (Tr) → Bool) (M : (Tr) → ℝ) (h : SupportsBit k p π o f M) :
    actual k (fun _ ↦ M) ≤ actual k (advantage k p π) + (1+weight k p) * bitLoss k o f := by
  simp only [bitLoss,actual,Finset.mul_expect,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro x _
  let Y := coarseView k (coarseUnit k) A s (integerBox k (rootRadius k) x)
  change M Y ≤ advantage k p π s Y + (1+weight k p)*flag (f Y ≠ s o)
  by_cases he : f Y = s o
  · simpa [flag,he] using h.2.2 s Y he
  rw [show flag (f Y ≠ s o) = 1 by simp [flag,he],mul_one]
  unfold advantage
  linarith only [h.2.1 Y,(rating_range k p s Y).1,(rating_range k p (π s) Y).2]

theorem bit_le_loss (g : (Tr) → Secret k) (o : Fin N) :
    bitLoss k o (fun Y ↦ g Y o) ≤ coarseLoss k (coarseUnit k) g (rootRadius k) := by
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro x _
  simp only [flag]
  split
  · rename_i h
    split
    · exact le_rfl
    · rename_i he
      exact (h (congrFun (not_ne_iff.mp he) o)).elim
  split <;> norm_num

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
