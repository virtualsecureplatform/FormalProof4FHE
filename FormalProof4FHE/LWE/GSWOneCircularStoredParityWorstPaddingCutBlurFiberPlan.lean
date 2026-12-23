import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberSplit

/-! # Low-row translations with a prescribed exterior -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

namespace Fiber

noncomputable def planned (U : Pairing k) (v : Secret k) (P : LowPlan k u)
    (G : (PairRows) → Bool) (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (G (respond k P (orient k U v s)
      (bareView k A (orient k U v s) (integerBox k b x))) = true)

theorem plan_eq (U : Pairing k) (v : Secret k) (P : LowPlan k u)
    (G : (PairRows) → Bool) (b : ℕ) :
    planned k U v P G b = bare k U v (G ∘ changeUpper k P) b := by
  unfold planned bare
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  symm
  apply Fintype.expect_equiv (planShift k P (orient k U v s) (integerBox k b x))
  intro A
  simp only [plan_simulate,Function.comp_apply]

theorem plan_bound (hl : Hard dimension) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Pairing i) (v : Secret i)
        (P : LowPlan i (carryMod i))
        (G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.left.card = Amplify.dim i →
        PlanSize i (lowLength i) (upperLength i) (K.eval i) P →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G} (J.eval i) →
        planned i U v P G (rootRadius i) ≤ density G + ε i := by
  obtain ⟨ε,hε,h⟩ := bare_bound hl (planBudget K+J)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  intro U v P G hu hp hg
  rw [plan_eq]
  refine (hi' U v _ hu ?_).trans (add_le_add (plan_density i P G).le le_rfl)
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hk]
    rfl
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (plan_gates i _ hr P K hp).series (hg.subst (changeUpper i P))




end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
