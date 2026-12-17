import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanLaw
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexFamily

/-! # Ordinary binary LWE with the exterior coordinates disclosed -/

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


def exteriorTest (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (F : extBits → System k → Bool) :=
  Prefix.padWith σ (fun s X ↦ pure (F (disclose k σ s) (baseRows k hk r X)))

noncomputable def exteriorMean (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (F : extBits → System k → Bool) :=
  rowMean k hk r (fun s e A ↦ outputValue k (F (disclose k σ s)) (plainCut k A s e))

private theorem swap_avg {α β : Type} [Fintype α] [Fintype β]
    (P : ProbComp α) (Q : ProbComp β) (F : α → β → ℝ) :
    expectation P (fun x ↦ expectation Q (F x)) =
      expectation Q (fun y ↦ expectation P (fun x ↦ F x y)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem exterior_gap (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (F : extBits → System k → Bool) :
    |exteriorMean k hk r σ F - (𝔼 b, uniformMean k (F b))| =
      LearningWithErrors.realAdvantage (binary d M₀ (narrow k)) (exteriorTest k hk r σ F) := by
  let K := fun s (X : Batch k) ↦ (pure (F (disclose k σ s) (baseRows k hk r X)) : ProbComp Bool)
  have hr := Prefix.realWith σ (narrow k) K (fun _ _ ↦ by
    simp only [K,disclose,Equiv.symm_apply_apply])
  have hu := Prefix.uniformWith σ (narrow k) K
  rw [show exteriorTest k hk r σ F = Prefix.padWith σ K from rfl,
    advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    probOutput_congr rfl hr,probOutput_congr rfl hu,PartialSearch.event,PartialSearch.event]
  apply congrArg abs
  congr 1
  · simp only [Pair.instanceDraw,Span.bind_E,expectation_pure,exteriorMean,rowMean]
    apply congrArg (expectation _)
    funext s
    rw [swap_avg]
    apply congrArg (expectation _)
    funext e
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      ← selected_uniform k hk r]
    simp only [K,baseRows,Function.comp_apply,inject_native,plainCut,outputValue]
    rfl
  simp only [K,disclose,Equiv.symm_apply_apply,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_congr rfl
  intro b _
  exact (base_uniform k hk r (outputValue k (F b))).symm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
