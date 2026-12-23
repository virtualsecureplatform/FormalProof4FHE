import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAssemblyLimit

/-! # Common good masks for all quadratic membership radii -/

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


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

noncomputable def jointMaskLoss (F : ℕ → System k → Bool) (b : ℕ) :=
  𝔼 A, if ∀ c ≤ b, exactAtMask k (F c) c A then (0:ℝ) else 1

theorem mask_exact_of_decode (g : System k → Secret k) (A : Coefficients k)
    (b : ℕ) (hd : decodes k g b A) (c : ℕ) (hc : c ≤ b) :
    exactAtMask k (accepts k g c) c A := by
  intro X hx
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fun h ↦ decide_eq_true (accepts_sound k g c X h)
  intro h
  obtain ⟨s,hs⟩ := exhaustive_sound k c X h
  have hr : equations k A s (fun j ↦ residual k s (productBit k s j) (X j)) = X := by
    funext j
    apply Prod.ext
    · exact (hx j).symm
    simp only [equations,residual,hx,add_sub_cancel]
  have he := hd s (fun j ↦ residual k s (productBit k s j) (X j))
    (fun j ↦ (hs j).trans hc)
  rw [hr] at he
  exact decide_eq_true (show consistent k (g X) X c by rw [he]; exact hs)

theorem joint_mask_bound (g : System k → Secret k) (b : ℕ) :
    jointMaskLoss k (accepts k g) b ≤ equationRisk k g b := by
  apply Finset.expect_le_expect
  intro A _
  by_cases h : decodes k g b A
  · rw [ite_eq_left h,ite_eq_left (mask_exact_of_decode k g A b h)]
  rw [ite_eq_right h]
  split <;> norm_num

theorem exact_masks_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop, ∃ F : ℕ → System i → Bool,
        (∀ c, Builds (systemWires i) {F c} (J.eval i) ∧ soundTest i (F c) c) ∧
        jointMaskLoss i F (Q.eval i) ≤ ε i := by
  obtain ⟨J,ε,hε,h⟩ := equations_of_failure hl hn
  refine ⟨testCost J,ε,hε,fun Q ↦ ?_⟩
  apply ((h Q).and_eventually (eventually_ge_atTop 1)).mono
  rintro i ⟨⟨g,hg,hr,_⟩,hk⟩
  exact ⟨accepts i g,fun c ↦ ⟨accepts_gates i hk g J hg c,accepts_sound i g c⟩,
    (joint_mask_bound i g _).trans hr⟩

theorem circular_of_joint_mask_loss (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ Q P : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ F : ℕ → System i → Bool,
        (∀ c, Builds (systemWires i) {F c} (J.eval i) ∧ soundTest i (F c) c) →
        1 ≤ ((P.eval i : ℕ):ℝ) * jointMaskLoss i F (Q.eval i)) :
    Circular := by
  by_contra hn
  obtain ⟨J,ε,hε,hs⟩ := exact_masks_of_failure hl hn
  obtain ⟨Q,P,hP⟩ := h J
  obtain ⟨i,⟨F,hF,hf⟩,ht,he⟩ := ((hs Q).and_eventually
    (hP.and (eventually_small (scaled P hε)))).exists
  exact he.not_ge ((ht F hF).trans (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
