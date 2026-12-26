import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideSign

/-! # Extracting a signed component from an arbitrary unit comparison -/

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


def moveOne (j : Edge k) (X : PairRows) (z : Z) := upperTranslate k X (Pi.single j z)

noncomputable def stepCurve (j : Edge k) (f : (PairRows) → Bool) (X : PairRows) :=
  fun z ↦ unitDifference k j f (moveOne k j X z)

omit [NeZero u] in
theorem step_center (j : Edge k) (f : (PairRows) → Bool) (X : PairRows) :
    strideMean k 1 (stepCurve k j f X) = 0 := by
  have he (z : Z) : slide k (Pi.single j 1) (moveOne k j X z) =
      moveOne k j X (z+1) := by
    apply Prod.ext
    · rfl
    funext i
    by_cases hi : i = j
    · subst i
      simp [slide,moveOne,upperTranslate,changeUpper,offsetTable,add_assoc]
    simp [slide,moveOne,upperTranslate,changeUpper,offsetTable,Pi.single_eq_of_ne hi]
  simp only [strideMean,stepCurve,unitDifference,one_mul,he,Finset.expect_sub_distrib]
  apply sub_eq_zero.mpr
  symm
  exact Fintype.expect_equiv (Equiv.addRight 1) _ _ (fun _ ↦ rfl)

noncomputable def strideComponent (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    strideBand k (2^r) (stepCurve k j f
      (trimmed k (pairEnds k j) s (coarseView k d A s (integerBox k b x))))

theorem strideComponent_sum (hk : 1 ≤ k) (j : Edge k) (f : (PairRows) → Bool) (d b : ℕ) :
    (∑ r ∈ Finset.range (upperLength k), strideComponent k j f d b r) =
      2 * trimGap k (pairEnds k j) j f d b := by
  simp only [strideComponent,trimGap,← Finset.expect_sum_comm,Finset.mul_expect]
  refine Finset.expect_congr rfl fun A _ ↦ Finset.expect_congr rfl fun s _ ↦
    Finset.expect_congr rfl fun x _ ↦ ?_
  let X := trimmed k (pairEnds k j) s (coarseView k d A s (integerBox k b x))
  have ht := stride_signed k hk _ (step_center k j f X) (fun _ ↦ 0) s
  have h0 : moveOne k j X 0 = X := by simp [moveOne,upperTranslate]
  simpa [weightSign,strideSum,stepCurve,h0] using! ht.symm

attribute [local irreducible] trimGap strideComponent in
theorem strideComponent_large (hk : 1 ≤ k) (j : Edge k) (f : (PairRows) → Bool) (d b : ℕ)
    (hg : stepTolerance k / 4 < trimGap k (pairEnds k j) j f d b) :
    ∃ r < upperLength k, stepTolerance k / 2 <
      (upperLength k : ℝ) * strideComponent k j f d b r := by
  by_contra! hn
  have hh := Finset.sum_le_sum (s := Finset.range (upperLength k))
    (fun r hr ↦ hn r (Finset.mem_range.mp hr))
  rw [← Finset.mul_sum,strideComponent_sum k hk] at hh
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  have hl : 0 < upperLength k := by unfold upperLength; positivity
  have ht := le_of_mul_le_mul_left hh (by exact_mod_cast hl : (0:ℝ) < upperLength k)
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
