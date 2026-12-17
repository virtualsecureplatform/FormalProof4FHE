import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPreferMajority

/-! # One majority output forces an error in complete recovery -/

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


theorem majority_support (o : Fin N) (c : Majority k o n)
    (h : ∀ j, Invariant k (c.U j) (c.test j)) (f : (Tr) → Bool)
    (hr : ∀ Y, 1 ≤ tally k o c (f Y) Y - tally k o c (!(f Y)) Y) :
    SupportsBit k (toPanel k o c) (changeBit k o) o f (fun _ ↦ 1) := by
  refine ⟨fun j ↦ exterior_bit k o (c.U j) (c.omitBit j),fun _ ↦ le_rfl,?_⟩
  intro t Y he
  rw [advantage,tally_rating k o c h,tally_rating k o c h]
  simpa only [changeBit,Equiv.coe_fn_mk,ite_true,he] using hr Y

theorem majority_error (hl : Hard dimension) (K R : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ (o : Fin (dimension i)) (c : Majority i o (K.eval i))
      (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
      (∑ j, c.w j) ≤ ((R.eval i : ℕ):ℝ) →
      (∀ j, Invariant i (c.U j) (c.test j)) →
      (∀ Y, 1 ≤ tally i o c (g Y o) Y - tally i o c (!(g Y o)) Y) →
      1 ≤ 2 * (1+((R.eval i : ℕ):ℝ)) * coarseLoss i (coarseUnit i) g (rootRadius i) := by
  filter_upwards [supported_error hl (K+1) R 1] with i hi
  intro o c g hw hv hm
  rw [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_one,mul_one] at hi
  have hh := majority_support i o c hv (fun Y ↦ g Y o) hm
  have he := hi o (fun Y ↦ g Y o) (toPanel i o c) (changeBit i o) (fun _ ↦ 1) hw hh (by simp [actual])
  exact he.trans (mul_le_mul_of_nonneg_left (bit_le_loss i g o) (by positivity))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
