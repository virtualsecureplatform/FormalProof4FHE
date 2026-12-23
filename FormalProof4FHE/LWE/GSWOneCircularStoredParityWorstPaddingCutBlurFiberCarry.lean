import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberPlan

/-! # Carry control on nonzero pair assignments -/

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

noncomputable def coarse (U : Pairing k) (v : Secret k) (P : LowPlan k u)
    (G : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (G (respond k P (orient k U v s)
      (deletePair k (orient k U v s) (coarseView k d A (orient k U v s) (integerBox k b x)))) = true)

private theorem outer_abs_mean {α : Type} [Fintype α] (F G : α → ℝ)
    (h : ∀ x, |F x| ≤ G x) : |𝔼 x, F x| ≤ 𝔼 x, G x := by
  apply abs_le.mpr
  constructor
  · rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).1
  exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).2

theorem coarse_le (U : Pairing k) (v : Secret k) (P : LowPlan k u)
    (G : (PairRows) → Bool) (d b : ℕ) (hd : 0 < d)
    (hv : ∀ s, orient k U v s ≠ fun _ ↦ false) :
    |coarse k U v P G d b - planned k U v P G b| ≤ coarsePenalty k u (N*d+b) := by
  let r := N*d+b
  have hc : (𝔼 A : PairMasks, 𝔼 s : Secret k, flag (carryBorder k r A (orient k U v s))) ≤
      coarsePenalty k u r := by
    rw [Finset.expect_comm]
    apply Finset.expect_le Finset.univ_nonempty
    intro s _
    refine (carry_border_rate k (orient k U v s) r).trans ?_
    simp only [flag,ite_eq_right (hv s),coarsePenalty,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ hc
  unfold coarse planned
  rw [← Finset.expect_sub_distrib]
  apply outer_abs_mean
  intro A
  rw [← Finset.expect_sub_distrib]
  apply outer_abs_mean
  intro s
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1)))
    (flag (carryBorder k r A (orient k U v s))),← Finset.expect_sub_distrib]
  apply outer_abs_mean
  intro x
  by_cases h : carryBorder k r A (orient k U v s)
  · simp only [flag,ite_eq_left h]
    split <;> split <;> norm_num
  have he (j : Edge k) : (integerBox k b x j).natAbs ≤ b := by
    unfold integerBox
    have := (x j).isLt
    omega
  rw [coarse_exact k d b hd A (orient k U v s) _ he h,delete_exact]
  simp only [sub_self,abs_zero]
  simp [flag,h]

theorem coarse_bound (hl : Hard dimension) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Pairing i) (v : Secret i)
        (P : LowPlan i (carryMod i))
        (G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.left.card = Amplify.dim i → (∀ s, orient i U v s ≠ fun _ ↦ false) →
        PlanSize i (lowLength i) (upperLength i) (K.eval i) P →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G} (J.eval i) →
        coarse i U v P G (coarseUnit i) (rootRadius i) ≤ density G + ε i := by
  obtain ⟨ε,hε,h⟩ := plan_bound hl K J
  refine ⟨_,negligible_ofReal_add hε truncation_negligible,h.mono ?_⟩
  intro i hi' U v P G hu hv hp hg
  have ht := (abs_le.mp (coarse_le i U v P G (coarseUnit i) (rootRadius i)
    (by unfold coarseUnit; positivity) hv)).2
  rw [← add_assoc]
  exact (sub_le_iff_le_add'.mp ht).trans (add_le_add (hi' U v P G hu hp hg) le_rfl)




end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
