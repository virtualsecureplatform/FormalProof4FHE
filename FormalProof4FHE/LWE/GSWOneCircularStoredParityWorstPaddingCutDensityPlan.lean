import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDensityBare

/-! # Decisional security of affine responses with exact carries -/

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

noncomputable def planAccept (P : LowPlan k u) (g : (PairRows) → Bool) (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (respond k P s (bareView k A s (integerBox k b x))) = true)

theorem plan_accept_eq (P : LowPlan k u) (g : (PairRows) → Bool) (b : ℕ) :
    planAccept k P g b = bareAccept k (g ∘ changeUpper k P) b := by
  unfold planAccept bareAccept
  rw [Finset.expect_comm,Finset.expect_comm (f := fun A s ↦
    𝔼 x, flag ((g ∘ changeUpper k P) (bareView k A s (integerBox k b x)) = true))]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  symm
  apply Fintype.expect_equiv (planShift k P s (integerBox k b x))
  intro A
  simp only [plan_simulate,Function.comp_apply]

theorem plan_pseudorandom (hl : Hard dimension) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (P : LowPlan i (carryMod i))
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        PlanSize i (lowLength i) (upperLength i) (K.eval i) P →
        (Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {g} (J.eval i)) →
        |planAccept i P g (rootRadius i) - density g| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := bare_pseudorandom hl (planBudget K + J)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  intro P g hp hg
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hk]
    rfl
  rw [plan_accept_eq,← plan_density i P g]
  apply hi'
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (plan_gates i _ hr P K hp).series (hg.subst (changeUpper i P))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
