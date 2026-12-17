import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountHigh
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstCompletion

/-! # High digits in the projected SIS experiment -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)


open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection

/-- The secret guess uses high bits only. The public residual in the SIS
candidate still uses the exact public prefix. -/
theorem circular_iff_high_joint (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, TopFits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (jointSuccess j (F j))) := by
  constructor
  · intro h B F hf
    exact (circular_iff_joint hl).mp h B F fun j i ↦
      ((include_top j).series (hf j i)).budget (by omega)
  intro h
  apply (circular_iff_high hl).mpr
  intro B F hf
  refine negligible_of_eventuallyLE ?_ (h B F hf)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  rw [exact_score]
  exact ENNReal.ofReal_le_ofReal (Rows.comparison j hj F).1

theorem high_joint_failure (hl : Hard dimension) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, TopFits j (F j) (B.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (jointSuccess j (F j))) := by
  rw [circular_iff_high_joint hl]
  push Not
  rfl

/-- Completion only needs to work for guesses from high digits. -/
def HighPreserves (allowed : SolverFamily → Prop) : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, TopFits j (F j) (B.eval j)) →
    ∃ (Q : Polynomial ℕ) (P : ∀ j, Completion j) (δ : ℕ → ℝ),
      allowed (fun j ↦ solveUniform j (F j) (P j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (lost j (F j) (P j))) ∧
      ∀ᶠ j in Filter.atTop, jointSuccess j (F j) ≤
        ((Q.eval j : ℕ) : ℝ) * accepted j (F j) (P j) + δ j

theorem restrict_completion {allowed : SolverFamily → Prop}
    (h : Worst.Preserves allowed) : HighPreserves allowed := by
  intro B F hf
  exact h B F fun j i ↦ ((include_top j).series (hf j i)).budget (by omega)

theorem uniform_from_high (hl : Hard dimension) {allowed : SolverFamily → Prop}
    (hp : HighPreserves allowed) (hc : ¬Circular) :
    ∃ S : SolverFamily, allowed S ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (successOn j (S j) ($ᵗ Columns j))) := by
  obtain ⟨B,F,hf,hn⟩ := (high_joint_failure hl).mp hc
  obtain ⟨Q,P,δ,hs,hd,he,hb⟩ := hp B F hf
  refine ⟨_,hs,fun h ↦ hn ?_⟩
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (scaled Q (negligible_ofReal_add h he)) hd)
  filter_upwards [hb] with j hj
  apply ENNReal.ofReal_le_ofReal
  rwa [accounting] at hj

theorem dual_from_high (hl : Hard dimension) {allowed : SolverFamily → Prop}
    (hp : HighPreserves allowed) (hc : ¬Circular) :
    ∃ S : SolverFamily, allowed S ∧ ¬negligible (fun j ↦ ENNReal.ofReal
      (LearningWithErrors.realAdvantage (Dual.problem j) (Dual.test j (S j)))) := by
  obtain ⟨S,hs,hn⟩ := uniform_from_high hl hp hc
  exact ⟨S,hs,fun h ↦ hn (Dual.secure S h)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
