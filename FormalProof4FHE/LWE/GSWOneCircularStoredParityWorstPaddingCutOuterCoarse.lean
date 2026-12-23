import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterPlan

/-! # Rounding for arbitrary exterior-dependent comparisons -/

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


noncomputable def outerCoarse (U : Finset (Fin N)) (P : Secret k → LowPlan k u)
    (G : Secret k → (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (G (maskOff k U s) (respond k (P (maskOff k U s)) s
      (deletePair k s (coarseView k d A s (integerBox k b x)))) = true)

private theorem outer_abs_mean {α : Type} [Fintype α] (F G : α → ℝ)
    (h : ∀ x, |F x| ≤ G x) : |𝔼 x, F x| ≤ 𝔼 x, G x := by
  apply abs_le.mpr
  constructor
  · rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).1
  exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).2

theorem outer_coarse_le (U : Finset (Fin N)) (P : Secret k → LowPlan k u)
    (G : Secret k → (PairRows) → Bool) (d b : ℕ) (hd : 0 < d) :
    |outerCoarse k U P G d b - outerPlan k U P G b| ≤ coarsePenalty k u (N*d+b) := by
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
  unfold outerCoarse outerPlan
  rw [← Finset.expect_sub_distrib]
  apply outer_abs_mean
  intro A
  rw [← Finset.expect_sub_distrib]
  apply outer_abs_mean
  intro s
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1)))
    (flag (carryBorder k r A s)),← Finset.expect_sub_distrib]
  apply outer_abs_mean
  intro x
  by_cases h : carryBorder k r A s
  · simp only [flag,ite_eq_left h]
    split <;> split <;> norm_num
  have he (j : Edge k) : (integerBox k b x j).natAbs ≤ b := by
    unfold integerBox
    have := (x j).isLt
    omega
  rw [coarse_exact k d b hd A s _ he h,delete_exact]
  simp only [sub_self,abs_zero]
  simp [flag,h]

theorem outer_coarse_upper_of_bound {dim : ℕ → ℕ} (hl : OuterBound dim) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (P : Secret i → LowPlan i (carryMod i))
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i →
        (∀ t, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P t)) →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        outerCoarse i U P G (coarseUnit i) (rootRadius i) ≤ outerDensity i U G + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_plan_upper_of_bound hl K J
  refine ⟨_,negligible_ofReal_add hε truncation_negligible,h.mono ?_⟩
  intro i hi' U P G hu hp hg
  have ht := (abs_le.mp (outer_coarse_le i U P G (coarseUnit i) (rootRadius i)
    (by unfold coarseUnit; positivity))).2
  rw [← add_assoc]
  exact (sub_le_iff_le_add'.mp ht).trans (add_le_add (hi' U P G hu hp hg) le_rfl)


theorem outer_coarse_upper {dim : ℕ → ℕ} (hl : Hard dim) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (P : Secret i → LowPlan i (carryMod i))
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i →
        (∀ t, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P t)) →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        outerCoarse i U P G (coarseUnit i) (rootRadius i) ≤ outerDensity i U G + ε i :=
  outer_coarse_upper_of_bound (outer_bound hl) K J

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
