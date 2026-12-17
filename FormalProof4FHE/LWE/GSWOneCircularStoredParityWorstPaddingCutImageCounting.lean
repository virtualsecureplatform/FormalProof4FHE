import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutImageSpace

/-! # The uniform success bound holds even when the space depends on the transcript -/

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
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur


noncomputable def spaceTest (C : Secret k ↪ (Word)) (A : (Tr) → Mat) (b : (Tr) → Word)
    (s : Secret k) (X : Tr) := inSpace k (A X) (b X) (C s)

private theorem count_flags {α : Type} [Fintype α] (g : α → Bool) :
    (𝔼 x, flag (g x = true)) =
      ((Finset.univ.filter (fun x ↦ g x = true)).card : ℝ) / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x ↦ g x = true), (1:ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      cases g x <;> simp [flag]
    _ = _ := by simp

theorem space_uniform (U : Finset (Fin N)) (C : Secret k ↪ (Word))
    (A : (Tr) → Mat) (b : (Tr) → Word) (h : m+U.card+k ≤ N) :
    outerDensity k U (spaceTest k C A b) ≤ (1/2:ℝ)^k := by
  unfold outerDensity density
  rw [Finset.expect_comm]
  refine le_trans ?_ (Finset.expect_const (ι := Tr) Finset.univ_nonempty _).le
  apply Finset.expect_le_expect
  intro X _
  have hc := space_count k U C (A X) (b X)
  rw [Fintype.card_subtype] at hc
  have hp : 2^(m+U.card) * 2^k ≤ (2:ℕ)^N := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h
  have he := (Nat.mul_le_mul_right (2^k) hc).trans hp
  rw [count_flags (fun s ↦ spaceTest k C A b (maskOff k U s) X)]
  simp only [spaceTest,
    Secret,Prediction.Bits,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast he

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
