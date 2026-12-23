import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterDensity

/-! # Affine comparisons and decision tests indexed by the exterior secret -/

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


noncomputable def outerPlan (U : Finset (Fin N)) (P : Secret k → LowPlan k u)
    (G : Secret k → (PairRows) → Bool) (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (G (maskOff k U s) (respond k (P (maskOff k U s)) s
      (bareView k A s (integerBox k b x))) = true)

theorem outer_plan_eq (U : Finset (Fin N)) (P : Secret k → LowPlan k u)
    (G : Secret k → (PairRows) → Bool) (b : ℕ) :
    outerPlan k U P G b = disclosedBare k U (fun t ↦ G t ∘ changeUpper k (P t)) b := by
  unfold outerPlan disclosedBare
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  symm
  apply Fintype.expect_equiv (planShift k (P (maskOff k U s)) s (integerBox k b x))
  intro A
  simp only [plan_simulate,Function.comp_apply]

theorem outer_plan_upper_of_bound {dim : ℕ → ℕ} (hl : OuterBound dim) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (P : Secret i → LowPlan i (carryMod i))
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i →
        (∀ t, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P t)) →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        outerPlan i U P G (rootRadius i) ≤ outerDensity i U G + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_bare_upper_of_bound hl (planBudget K+J)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  intro U P G hu hp hg
  rw [outer_plan_eq]
  refine (hi' U _ hu ?_).trans (add_le_add
    (Finset.expect_le_expect fun s _ ↦ (plan_density i (P (maskOff i U s)) (G (maskOff i U s))).le)
    le_rfl)
  intro t
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hk]
    rfl
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (plan_gates i _ hr (P t) K (hp t)).series ((hg t).subst (changeUpper i (P t)))


theorem outer_plan_upper {dim : ℕ → ℕ} (hl : Hard dim) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (P : Secret i → LowPlan i (carryMod i))
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i →
        (∀ t, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P t)) →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        outerPlan i U P G (rootRadius i) ≤ outerDensity i U G + ε i :=
  outer_plan_upper_of_bound (outer_bound hl) K J

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
