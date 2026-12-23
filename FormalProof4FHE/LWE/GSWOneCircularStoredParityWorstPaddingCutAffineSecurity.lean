import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineGates

/-! # Hardness for affine high corrections chosen after low samples -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

omit [NeZero u] in
theorem plan_gates (l : ℕ) (hr : D = 2^(upperLength k)) (P : LowPlan k u)
    (K : Polynomial ℕ) (hp : PlanSize k l (upperLength k) (K.eval k) P) :
    Builds (carryWires k u l (upperLength k))
      (pull (changeUpper k P) (carryWires k u l (upperLength k))) ((planBudget K).eval k) := by
  refine (change_gates k l _ hr _ P hp).budget ?_
  have hl : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [planBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,adder,upperLength]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
  exact le_of_eq (by ring)

theorem plan_hard (hl : Hard dimension) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (P : LowPlan i (carryMod i))
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        PlanSize i (lowLength i) (upperLength i) (K.eval i) P →
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (J.eval i)) →
        planHit i P g (rootRadius i) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := bare_hard hl (planBudget K + J)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  intro P g hp hg
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hk]
    rfl
  rw [plan_hit_eq]
  apply hi'
  intro o
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (plan_gates i _ hr P K hp).series ((hg o).subst (changeUpper i P))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
