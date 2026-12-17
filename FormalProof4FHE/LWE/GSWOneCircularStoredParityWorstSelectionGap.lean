import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualHardness
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelection

/-! # Separating a uniform SIS reduction from unrestricted selection -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-- Only nonnegligibility needs to transfer. No pointwise comparison of rates is required. -/
def DraftTransfer : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
    ¬negligible (fun j ↦ ENNReal.ofReal (jointSuccess j (F j))) →
    ∃ (A : Polynomial ℕ) (D : ∀ j, Columns j → Batch j),
      (∀ j, BatchSize (matrixWires j) (width j) (D j) (A.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal
        (accepted j (F j) (completeView j (deterministicDraft j (D j)))))

theorem uniform_failure_of_transfer (hl : Hard dimension) (ht : DraftTransfer)
    (hc : ¬Circular) : ¬UniformSIS := by
  intro hs
  apply hc
  rw [circular_iff_joint hl]
  intro B F hf
  by_contra hn
  obtain ⟨A,D,hd,ha⟩ := ht B F hf hn
  let P := fun j ↦ deterministicDraft j (D j)
  let S := fun j ↦ solveUniform j (F j) (completeView j (P j))
  have he : MatrixCircuit S :=
    ⟨solverPoly A B,fun j ↦ answerOn j (D j) (F j),fun j ↦ solve_eq j _ _,
      fun j ↦ answer_gates j A B _ _ (hd j) (hf j)⟩
  apply ha
  simp_rw [accounting]
  exact negligible_ofReal_add (hs S he) (loss_negligible F P)

/-- The very same F succeeds on genuine keys and with unrestricted selection,
while every polynomial draft has negligible acceptance. -/
def SelectionGap : Prop :=
  ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) ∧
    ¬negligible (fun j ↦ ENNReal.ofReal (jointSuccess j (F j))) ∧
    ¬negligible (fun j ↦ ENNReal.ofReal (successOn j (search j (F j)) ($ᵗ Columns j))) ∧
    ∀ (A : Polynomial ℕ) (D : ∀ j, Columns j → Batch j),
      (∀ j, BatchSize (matrixWires j) (width j) (D j) (A.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (accepted j (F j) (completeView j (deterministicDraft j (D j)))))

theorem gap_iff : SelectionGap ↔ ¬DraftTransfer := by
  constructor
  · rintro ⟨B,F,hf,hn,_,ha⟩ ht
    obtain ⟨A,D,hd,he⟩ := ht B F hf hn
    exact he (ha A D hd)
  intro h
  unfold DraftTransfer at h
  push Not at h
  obtain ⟨B,F,hf,hn,ha⟩ := h
  refine ⟨B,F,hf,hn,?_,ha⟩
  intro hs
  apply hn
  have hp := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hs (negligible_ofReal_add hp (negligible_ofReal_add hp hp)))
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (search_bound j (F j) hj).trans (add_le_add le_rfl (by
    linarith only [show 0 ≤ (1/2:ℝ)^j by positivity]))

theorem failure_cases (hc : ¬Circular) :
    ¬Hard dimension ∨ ¬UniformSIS ∨ SelectionGap := by
  by_cases hl : Hard dimension
  · by_cases ht : DraftTransfer
    · exact Or.inr (Or.inl (uniform_failure_of_transfer hl ht hc))
    exact Or.inr (Or.inr (gap_iff.mpr ht))
  exact Or.inl hl

theorem failure_iff_gap (hl : Hard depth) : ¬Circular ↔ SelectionGap := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl
  constructor
  · intro hc
    exact ((failure_cases hc).resolve_left (not_not.mpr hn)).resolve_left
      (not_not.mpr (uniformSIS_of_binary hl))
  rintro ⟨B,F,hf,h,_⟩ hc
  exact h ((circular_iff_joint hn).mp hc B F hf)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
