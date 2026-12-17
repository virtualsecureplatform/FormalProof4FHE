import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideMean

/-! # The parity character of a translated signed difference -/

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


def strideSum (w : Fin N → ℕ) (s : Secret k) : ℕ := ∑ i, if s i then w i else 0

noncomputable def weightSign (w : Fin N → ℕ) (s : Secret k) : ℝ :=
  if strideSum k w s % 2 = 0 then 1 else -1

theorem stride_flip (a : Z) (F : Z → ℝ) :
    strideBand k a (fun z ↦ F (z+a)) = -strideBand k a F := by
  unfold strideBand
  simp_rw [show ∀ z : Z, z+a+a = z+(2*a)*1 by intro z; ring]
  rw [stride_shift k (2*a) 1 F]
  ring

theorem stride_character (a : Z) (F : Z → ℝ) (t : ℕ) :
    strideBand k a F = (if t % 2 = 0 then (1:ℝ) else -1) *
      strideBand k a (fun z ↦ F (z+a*t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hh := stride_flip k a (fun z ↦ F (z+a*t))
    simp only [show ∀ z : Z, z+a+a*t = z+a*(t+1) by intro z; ring] at hh
    rw [Nat.cast_succ,hh]
    refine ih.trans ?_
    by_cases h : t%2 = 0
    · simp [h,show (t+1)%2 ≠ 0 by omega]
    simp [h,show (t+1)%2 = 0 by omega]

theorem stride_signed (hk : 1 ≤ k) (F : Z → ℝ) (h : strideMean k 1 F = 0)
    (w : Fin N → ℕ) (s : Secret k) :
    2 * F 0 = ∑ r ∈ Finset.range (upperLength k), weightSign k w s *
      strideBand k (2^r) (fun z ↦ F (z+2^r*(strideSum k w s : Z))) := by
  have hr : D = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have hz : (2:Z)^(upperLength k) = 0 := by
    have ht := ZMod.natCast_self D
    rw [← show ((2^(upperLength k) : ℕ) : Z) = (2:Z)^(upperLength k) by norm_cast,← hr]
    exact ht
  have ht := stride_telescope k (upperLength k) F
  rw [hz,h,sub_zero,show strideMean k 0 F = F 0 by simp [strideMean]] at ht
  refine ht.symm.trans (Finset.sum_congr rfl ?_)
  intro r _
  exact stride_character k _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
