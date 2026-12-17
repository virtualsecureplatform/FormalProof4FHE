import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideHit

/-! # Circuit accounting for parity prediction -/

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


noncomputable def strideBudget (J : Polynomial ℕ) :=
  planBudget 0 + (planBudget 0 + J) + 1

theorem stride_test_gates (hk : 1 ≤ k) (j : Edge k) (w : Fin N → ℕ) (J : Polynomial ℕ)
    (f : (Tr) → Bool) (hf : Builds Src {f} (J.eval k)) (a z : Z) :
    Builds Src {strideTest k j w f a z} ((planBudget 0+J).eval k) := by
  have hr : D = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  let Y := strideTable k j w a z
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton,strideTest] using!
    (plan_gates k _ hr (u := carryMod k) (fun _ ↦ Y) 0
      (by rw [Polynomial.eval_zero]; exact flat_plan k _ _ _)).series
        (hf.subst (changeUpper k (fun _ ↦ Y)))

theorem stride_upper (hk : 1 ≤ k) (j : Edge k) (w : Fin N → ℕ) (J : Polynomial ℕ)
    (f : (Tr) → Bool) (hf : Builds Src {f} (J.eval k)) (d b r : ℕ) (c : ℝ)
    (h : ∀ g : (Tr) → Bool, Builds Src {g} ((strideBudget J).eval k) →
      strideHit k j w g d b ≤ c) : strideSuccess k j w f d b r ≤ c := by
  let L := planBudget 0 + (planBudget 0 + J)
  have both (g : (Tr) → Bool) (hg : Builds Src {g} (L.eval k)) :
      strideHit k j w g d b ≤ c ∧ strideHit k j w (fun X ↦ !(g X)) d b ≤ c := by
    constructor
    · apply h
      change Builds _ _ ((L+1).eval k)
      rw [Polynomial.eval_add]
      exact hg.budget (Nat.le_add_right _ _)
    apply h
    change Builds _ _ ((L+1).eval k)
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine hg (Builds.constant _ false) (fun x _ ↦ !x)
  let g := fun z ↦ strideTest k j w f (2^r) z
  have hg (z) : Builds Src {g z} ((planBudget 0+J).eval k) :=
    stride_test_gates k hk j w J f hf _ z
  have hp (z) : Builds Src {g z} (L.eval k) :=
    (hg z).budget (by unfold L; simp only [Polynomial.eval_add]; exact Nat.le_add_left _ _)
  have hs (z) : Builds Src {g z ∘ slide k (Pi.single j 1)} (L.eval k) :=
    slide_gates k hk _ _ (hg z) _
  apply Finset.expect_le Finset.univ_nonempty
  intro t _
  let y := 2*2^r*t
  have ha := add_le_add (add_le_add (both _ (hp y)).1 (both _ (hs y)).2)
    (add_le_add (both _ (hs (y+2^r))).1 (both _ (hp (y+2^r))).2)
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr (ha.trans (by linarith))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
