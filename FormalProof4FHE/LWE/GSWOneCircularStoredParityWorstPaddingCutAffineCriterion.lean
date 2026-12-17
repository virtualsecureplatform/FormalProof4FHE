import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineDecision

/-! # A weak decision criterion for the original fresh GSW game -/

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

theorem low_room (hk : 1 ≤ k) : (2*rootRadius k+1)*2 ≤ carryMod k := by
  have hb : 0 < rootRadius k := by unfold rootRadius; positivity
  have hd : 8 ≤ coarseUnit k := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k+2+Nat.sqrt k)
  rw [carry_factor]
  exact le_trans (by omega) (Nat.mul_le_mul_left (rootRadius k) hd)

theorem affine_accept_small (hl : Hard dimension) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (P : LowPlan i (carryMod i))
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        PlanSize i (lowLength i) (upperLength i) (K.eval i) P →
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (J.eval i)) →
        affineAccept i P (validateLow i (rootRadius i) g) (coarseUnit i) (rootRadius i) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := plan_hard hl K J
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hε truncation_negligible)
    collision_small,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with i hi' hk
  intro P g hp hg
  refine (affine_sound i hk P g _ _ (low_room i (by omega))).trans (add_le_add ?_ le_rfl)
  exact (plan_coarse_le i P g _ _ (by unfold coarseUnit; positivity)).trans
    (add_le_add (hi' P g hp hg) le_rfl)

/-- Each test may have its own efficient low-dependent affine comparison.
Only an inverse-polynomial sum of decision errors is required. -/
def WeakAffineDecision : Prop :=
  ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ∃ P : LowPlan i (carryMod i),
        PlanSize i (lowLength i) (upperLength i) (K.eval i) P ∧
        1 ≤ ((R.eval i : ℕ):ℝ) *
          (genuineReject i f (coarseUnit i) (rootRadius i) +
            affineAccept i P f (coarseUnit i) (rootRadius i))

theorem circular_of_weak_affine (hl : Hard dimension) (h : WeakAffineDecision) :
    Circular := by
  apply circular_of_coarse_loss hl
  intro J
  obtain ⟨K,R,hR⟩ := h (testCost J)
  obtain ⟨ε,hε,hs⟩ := affine_accept_small hl K J
  refine ⟨2*R,?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (2*R) hε)] with i hi' ht he
  intro g hg
  obtain ⟨P,hp,ha⟩ := hi' _ (validate_low_gates i g J hg (rootRadius i))
  have hx := ha.trans (mul_le_mul_of_nonneg_left
    (add_le_add (genuine_complete i g _ _) (ht P g hp hg)) (Nat.cast_nonneg _))
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  linarith only [he,hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
