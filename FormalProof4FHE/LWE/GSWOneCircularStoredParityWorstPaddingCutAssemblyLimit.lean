import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMaskExact

/-! # Limits of local assembly even after discarding mask fibers -/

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

theorem assembly_mask_bound (hl : Hard dimension) (L : Polynomial ℕ) (d : ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (F : System i → Bool) (U : Questions i (L.eval i)),
        soundTest i F (narrowPrecision i) →
        uniformMass i {X | assembledRows i U F X d} ≤ maskLoss i F (narrowPrecision i) + ε i := by
  obtain ⟨ε,hε,he⟩ := cover_transfer hl (strategyCost L d)
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add collision_small hε) collision_small,?_⟩
  filter_upwards [eventually_ge_atTop 3,exhaustive_eventually,fragment_rare] with i hk hr hu
  intro F U hf
  refine le_trans (b := uniformMass i {X | ¬strategyGap i U F X d}) ?_ ?_
  · apply Finset.expect_le_expect
    intro X _
    by_cases ha : assembledRows i U F X d
    · simp [ha,assembly_excludes_gap i U F X (by omega) hf ha]
    simp only [Set.mem_ofPred_eq,ha,↓reduceIte]
    split <;> simp
  have ht := he i hk F _ (case_cover i _) (strategy_gates i U F L rfl d)
  refine (gap_mass i U F d).trans ?_
  rw [← add_assoc,← add_assoc]
  exact add_le_add (ht.trans (add_le_add ((risk_le_mask_loss i F _).trans
    (add_le_add le_rfl hr)) le_rfl))
    (hu.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

theorem exhaustive_assembly_small (hl : Hard dimension) (L : Polynomial ℕ) (d : ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ U : Questions i (L.eval i),
        uniformMass i {X | assembledRows i U (exhaustiveCut i (narrowPrecision i)) X d} ≤ ε i := by
  obtain ⟨ε,hε,he⟩ := assembly_mask_bound hl L d
  refine ⟨ε,hε,?_⟩
  filter_upwards [he] with i hi'
  intro U
  have hz : maskLoss i (exhaustiveCut i (narrowPrecision i)) (narrowPrecision i) = 0 := by
    simp [maskLoss,exactAtMask]
  simpa only [hz,zero_add] using hi' _ U (exhaustive_sound i _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
