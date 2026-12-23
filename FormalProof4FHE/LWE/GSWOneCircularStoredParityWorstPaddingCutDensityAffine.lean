import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDensityPlan

/-! # Computational pseudorandomness of the complete affine comparison -/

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

private theorem mean_abs_gap {α : Type} [Fintype α] (F G : α → ℝ)
    (h : ∀ x, |F x| ≤ G x) : |𝔼 x, F x| ≤ 𝔼 x, G x := by
  apply abs_le.mpr
  constructor
  · rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).1
  exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).2

theorem plan_truncation (P : LowPlan k u) (g : (PairRows) → Bool)
    (d b : ℕ) (hd : 0 < d) :
    |affineAccept k P g d b - planAccept k P g b| ≤ coarsePenalty k u (N*d+b) := by
  let r := N*d+b
  have hc : (𝔼 A : PairMasks, 𝔼 s : Secret k, flag (carryBorder k r A s)) ≤
      coarsePenalty k u r := by
    rw [Finset.expect_comm]
    refine le_trans (Finset.expect_le_expect (fun s _ ↦ carry_border_rate k (u := u) s r)) ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      Fintype.expect_eq_sum_div_card]
    have hz : (∑ s : Secret k, flag (s = fun _ ↦ false)) = 1 := by
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp [flag]
      · intro s _ hs
        simp [flag,hs]
      simp
    rw [hz]
    simp [Secret,coarsePenalty]
  refine le_trans ?_ hc
  unfold affineAccept planAccept
  rw [← Finset.expect_sub_distrib]
  apply mean_abs_gap
  intro A
  rw [← Finset.expect_sub_distrib]
  apply mean_abs_gap
  intro s
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1)))
    (flag (carryBorder k r A s)),← Finset.expect_sub_distrib]
  apply mean_abs_gap
  intro x
  by_cases h : carryBorder k r A s
  · simp only [flag,ite_eq_left h]
    split <;> split <;> norm_num
  have he (j : Edge k) : (integerBox k b x j).natAbs ≤ b := by
    unfold integerBox
    have := (x j).isLt
    omega
  rw [coarse_exact k d b hd A s _ he h,delete_exact]
  simp [flag,h]

theorem affine_pseudorandom (hl : Hard dimension) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (P : LowPlan i (carryMod i))
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        PlanSize i (lowLength i) (upperLength i) (K.eval i) P →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        |affineAccept i P g (coarseUnit i) (rootRadius i) - density g| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := plan_pseudorandom hl K J
  refine ⟨_,negligible_ofReal_add truncation_negligible hε,?_⟩
  apply h.mono
  intro i hi' P g hp hg
  exact (abs_sub_le _ (planAccept i P g (rootRadius i)) _).trans (add_le_add
    (plan_truncation i P g _ _ (by unfold coarseUnit; positivity)) (hi' P g hp hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
