import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitCorners

/-! # Boolean circuits for upper endpoint and corner tests -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation

noncomputable def topBudget : Polynomial ℕ :=
  size*size*((2*(Polynomial.X+1)+1)+1)+1

theorem top_gates (hk : 1 ≤ k) :
    Builds Src {fun X : Tr ↦ decide (topEntry k X)} (topBudget.eval k) := by
  have hr : D = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have hb (j : Edge k) : Has Src (upperLength k) (fun X ↦ (X.2 j).2) 0 := by
    apply Builds.wires
    rintro _ ⟨d,rfl⟩
    exact Or.inr ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨j,d,rfl⟩),rfl⟩
  have ht (j : Edge k) : Builds Src {fun X : Tr ↦ decide (¬ (D-1 ≤ ((X.2 j).2).val))}
      (upperLength k+1) := by
    simpa only [decide_not,zero_add,add_zero] using!
      combine (threshold hr (hb j) (D-1)) (Builds.constant _ false) (fun x _ ↦ !x)
  have hall := every (fun j (X : Tr) ↦ ¬ (D-1 ≤ ((X.2 j).2).val)) ht
  have hh : (fun X : Tr ↦ decide (topEntry k X)) =
      fun X : Tr ↦ !(decide (∀ j, ¬ (D-1 ≤ ((X.2 j).2).val))) := by
    funext X
    rw [← decide_not]
    apply decide_eq_decide.mpr
    simp only [topEntry,not_forall,not_not]
    apply exists_congr
    intro j
    have := ((X.2 j).2).val_lt
    omega
  rw [hh]
  refine (combine hall (Builds.constant _ false) (fun x _ ↦ !x)).budget ?_
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [topBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,upperLength,add_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _

noncomputable def alertBudget (J : Polynomial ℕ) := topBudget + (J+J+1)+1

theorem alert_gates (hk : 1 ≤ k) (J : Polynomial ℕ)
    (σ : PublicPart k (carryMod k) → Edge k → Bool) (g : (Tr) → Bool)
    (hh : Builds Src {g ∘ corner k σ} (J.eval k))
    (hl : Builds Src {g ∘ corner k (opposite k σ)} (J.eval k)) :
    Builds Src {cornerAlert k σ g} ((alertBudget J).eval k) := by
  have h := combine (top_gates k hk) (combine hh hl (fun x y ↦ decide (x ≠ y))) (· || ·)
  simpa only [alertBudget,Polynomial.eval_add,Polynomial.eval_one,cornerAlert,
    Function.comp_apply] using! h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
