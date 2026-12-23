import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitGates

/-! # Combining a family of corner tests with arbitrary public information -/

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

noncomputable def anyAlert (a : Fin m → (PairRows) → Bool) (X : PairRows) :=
  decide (∃ i, a i X = true)

theorem any_density (a : Fin m → (PairRows) → Bool) (p : ℝ)
    (ha : ∀ i, density (a i) ≤ p) :
    density (anyAlert k a) ≤ m*p := by
  refine le_trans (b := 𝔼 X, ∑ i, flag (a i X = true)) (Finset.expect_le_expect ?_) ?_
  · intro X _
    have hn (i : Fin m) (_ : i ∈ Finset.univ) : 0 ≤ flag (a i X = true) := by
      unfold flag
      split <;> norm_num
    by_cases h : ∃ i, a i X = true
    · obtain ⟨i,hi⟩ := h
      refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ i))
      simp [anyAlert,flag,hi,show ∃ j, a j X = true from ⟨i,hi⟩]
    simpa [anyAlert,flag,h] using Finset.sum_nonneg hn
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun i _ ↦ ha i)).trans ?_
  simp

noncomputable def anyBudget (M J : Polynomial ℕ) := M*(J+1+1)+1

theorem any_gates (M J : Polynomial ℕ) (a : Fin (M.eval k) → (Tr) → Bool)
    (ha : ∀ i, Builds Src {a i} (J.eval k)) :
    Builds Src {anyAlert k a} ((anyBudget M J).eval k) := by
  have ht (i) : Builds Src {fun X ↦ decide (¬ a i X = true)} (J.eval k+1) := by
    simpa only [decide_not,decide_eq_true_eq,add_zero] using!
      combine (ha i) (Builds.constant _ false) (fun x _ ↦ !x)
  have hall := IntervalCover.Circuit.Gates.Validation.every (fun i X ↦ ¬ a i X = true) ht
  have hh : anyAlert k a = fun X ↦ !(@decide (∀ i, ¬ a i X = true) Fintype.decidableForallFintype) := by
    funext X
    apply Bool.eq_iff_iff.mpr
    simp only [anyAlert,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,not_forall,not_not]
  rw [hh]
  simpa only [anyBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Fintype.card_fin,add_zero] using! combine hall (Builds.constant _ false) (fun x _ ↦ !x)

def CornerFamily (M J : Polynomial ℕ) (f : (Tr) → Bool) :=
  ∃ (g : Fin (M.eval k) → (Tr) → Bool)
    (σ : Fin (M.eval k) → PublicPart k (carryMod k) → Edge k → Bool),
    (∀ i, BetweenCorners k (σ i) (g i)) ∧
    (∀ i, Builds Src {g i ∘ corner k (σ i)} (J.eval k)) ∧
    (∀ i, Builds Src {g i ∘ corner k (opposite k (σ i))} (J.eval k)) ∧
    ∀ X Y, publicPart k X = publicPart k Y → (∀ i, g i X = g i Y) → f X = f Y

theorem family_alarm (hk : 1 ≤ k) (M J : Polynomial ℕ) (f : (Tr) → Bool)
    (h : CornerFamily k M J f) :
    ∃ a : (Tr) → Bool, Builds Src {a} ((anyBudget M (alertBudget J)).eval k) ∧
      CoversBumps k f a ∧ density a ≤ ((M.eval k : ℕ) : ℝ) * (2*edgeFraction k) := by
  obtain ⟨g,σ,hb,hh,hl,hf⟩ := h
  let a := fun i ↦ cornerAlert k (σ i) (g i)
  refine ⟨anyAlert k a,any_gates k M _ a (fun i ↦
    alert_gates k hk J _ _ (hh i) (hl i)),?_,
    any_density k a _ (fun i ↦ alert_density k _ _ (hb i))⟩
  intro X z he
  apply decide_eq_true
  by_contra hn
  apply he
  apply hf (bumpBody k X z) X rfl
  intro i
  by_contra ht
  exact hn ⟨i,corners_cover k _ _ (hb i) X z ht⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
