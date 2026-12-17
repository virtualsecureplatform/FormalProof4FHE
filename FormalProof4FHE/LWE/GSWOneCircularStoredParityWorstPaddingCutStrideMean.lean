import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlidePair

/-! # A finite decomposition into signed differences at powers of two -/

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


noncomputable def strideMean (a : Z) (F : Z → ℝ) := 𝔼 z, F (a*z)

noncomputable def strideBand (a : Z) (F : Z → ℝ) :=
  strideMean k (2*a) F - strideMean k (2*a) (fun z ↦ F (z+a))

theorem stride_shift (a b : Z) (F : Z → ℝ) :
    strideMean k a (fun z ↦ F (z+a*b)) = strideMean k a F := by
  apply Fintype.expect_equiv (Equiv.addRight b)
  intro z
  simp [mul_add]

theorem stride_pair (a b : Z) (F : Z → ℝ) :
    strideMean k (2*a) (fun z ↦ F (z+a*b)) +
      strideMean k (2*a) (fun z ↦ F (z+a*(b+1))) =
    strideMean k (2*a) F + strideMean k (2*a) (fun z ↦ F (z+a)) := by
  have hb : ∃ t : Z, b = 2*t ∨ b = 2*t+1 := by
    refine ⟨((b.val/2 : ℕ) : Z),?_⟩
    rcases (show b.val = 2*(b.val/2) ∨ b.val = 2*(b.val/2)+1 by omega) with h|h
    · left
      simpa using congrArg (Nat.cast : ℕ → Z) h
    right
    simpa using congrArg (Nat.cast : ℕ → Z) h
  obtain ⟨t,ht|ht⟩ := hb
  · subst b
    simp_rw [show ∀ z : Z, z+a*(2*t) = z+2*a*t by intro z; ring,
      show ∀ z : Z, z+a*(2*t+1) = z+2*a*t+a by intro z; ring]
    rw [stride_shift,stride_shift k (2*a) t (fun z ↦ F (z+a))]
  subst b
  simp_rw [show ∀ z : Z, z+a*(2*t+1) = z+2*a*t+a by intro z; ring,
    show ∀ z : Z, z+a*(2*t+1+1) = z+2*a*(t+1) by intro z; ring]
  rw [stride_shift k (2*a) t (fun z ↦ F (z+a)),stride_shift,add_comm]

theorem stride_split (a : Z) (F : Z → ℝ) :
    2 * strideMean k a F =
      strideMean k (2*a) F + strideMean k (2*a) (fun z ↦ F (z+a)) := by
  have hm (c : Z) :
      (𝔼 b, strideMean k (2*a) (fun z ↦ F (z+a*(b+c)))) = strideMean k a F := by
    unfold strideMean
    rw [Finset.expect_comm]
    refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Z))
      (𝔼 z, F (a*z)))
    apply Finset.expect_congr rfl
    intro t _
    apply Fintype.expect_equiv (Equiv.addRight (c+2*t))
    intro z
    simp only [Equiv.coe_addRight]
    congr 1
    ring
  rw [two_mul]
  refine (congrArg₂ (· + ·) (hm 0) (hm 1)).symm.trans ?_
  rw [← Finset.expect_add_distrib]
  simp only [add_zero,stride_pair,Finset.expect_const Finset.univ_nonempty]

theorem stride_telescope (l : ℕ) (F : Z → ℝ) :
    (∑ r ∈ Finset.range l, strideBand k (2^r) F) =
      2 * (strideMean k (2^l) F - strideMean k 1 F) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,ih,pow_succ',strideBand]
    linarith only [stride_split k (2^l) F]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
