import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExhaustivePrefix

/-! # Exact quadratic membership on a whole mask fiber -/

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


def exactAtMask (F : System k → Bool) (b : ℕ) (A : Coefficients k) :=
  ∀ X : System k, (∀ j, (X j).1 = A j) → F X = exhaustiveCut k b X

noncomputable def maskLoss (F : System k → Bool) (b : ℕ) :=
  𝔼 A, if exactAtMask k F b A then (0:ℝ) else 1

theorem reconstruct_cut (hk : 1 ≤ k) (C : Coefficients k) (X : System k)
    (hx : ∀ j, (X j).1 = (C - incident k) j) (s : Secret k) :
    cutSystem k C s (fun j ↦ residual k s (productBit k s j) (X j)) (cutBits k s) = X := by
  funext j
  apply Prod.ext
  · exact (hx j).symm
  simp only [cutSystem]
  rw [residual,hx,Pi.sub_apply,dotProduct_sub,cut_identity k hk]
  abel

theorem mask_exact_of_reader (hk : 1 ≤ k) (F : System k → Bool) (b : ℕ)
    (hf : soundTest k F b) (C : Coefficients k) (hr : readsCut k F b C) :
    exactAtMask k F b (C - incident k) := by
  intro X hx
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fun h ↦ decide_eq_true (hf X h)
  intro h
  obtain ⟨s,hs⟩ := exhaustive_sound k b X h
  have ha := (hr s (fun j ↦ residual k s (productBit k s j) (X j)) hs _).mpr rfl
  rwa [reconstruct_cut k hk C X hx s] at ha

theorem mask_loss_eq (F : System k → Bool) (b : ℕ) :
    maskLoss k F b =
      𝔼 C, if exactAtMask k F b (C - incident k) then (0:ℝ) else 1 :=
  (Fintype.expect_equiv (Equiv.subRight (incident k)) _
    (fun A ↦ if exactAtMask k F b A then (0:ℝ) else 1) (fun _ ↦ rfl)).symm

theorem mask_loss_le (hk : 1 ≤ k) (F : System k → Bool) (b : ℕ) (hf : soundTest k F b) :
    maskLoss k F b ≤ cutRisk k F b := by
  rw [mask_loss_eq]
  apply Finset.expect_le_expect
  intro C _
  by_cases hr : readsCut k F b C
  · simp [hr,mask_exact_of_reader k hk F b hf C hr]
  simp only [ite_eq_right hr]
  split <;> norm_num

theorem risk_le_mask_loss (F : System k → Bool) (b : ℕ) :
    cutRisk k F b ≤ maskLoss k F b + cutRisk k (exhaustiveCut k b) b := by
  rw [mask_loss_eq,cutRisk,cutRisk,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro C _
  have ht : exactAtMask k F b (C - incident k) → readsCut k (exhaustiveCut k b) b C →
      readsCut k F b C := by
    intro he hr s e hn v
    rw [he _ (fun _ ↦ rfl)]
    exact hr s e hn v
  split <;> split <;> split <;> norm_num
  grind

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
