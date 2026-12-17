import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstRebuild

/-! # Finite selection of accepted completions and its statistical loss -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
open Correction.Affine.Rigidity.Public.Rows (accepts nonzero)
open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto

open Correction.Affine.Rigidity.Public.Rows (rows)
open LeftoverHash

variable (f : Guess k) (G : Draft k)


open Correction.Affine.Rigidity.Public (display operational)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

def passes (C : Columns k) (X : Batch k) :=
  accepts k (raw k (finish k C X)) (f (finish k C X))

/-- A finite search specification. No polynomial running time is claimed. -/
noncomputable def selectDraft (C : Columns k) : Batch k :=
  if h : ∃ X, passes k f C X then Classical.choose h else 0

noncomputable def exhaustive : Draft k := fun C ↦ pure (selectDraft k f C)

theorem selects (C : Columns k) (X : Batch k) (h : passes k f C X) :
    passes k f C (selectDraft k f C) := by
  have he : ∃ Y, passes k f C Y := ⟨X,h⟩
  rw [selectDraft,dite_eq_left he]
  exact Classical.choose_spec he

theorem own (H : HSeed k) (X : Batch k) :
    finish k (matrix k H (save X)) X = save X := by
  apply finish_fixed
  simp only [seedOf,matrix,readView_storeTranscript]
  rfl

noncomputable def best (C : Columns k) :=
  if passes k f C (selectDraft k f C) then (1:ℝ) else 0

theorem best_eq :
    accepted k f (completeView k (exhaustive k f)) =
      expectation ($ᵗ Columns k) (best k f) := by
  simp only [accepted,rate,completeView,exhaustive,expectation_map,expectation_pure]
  rfl

theorem dominates : accepted k f (completeView k G) ≤
    accepted k f (completeView k (exhaustive k f)) := by
  rw [best_eq]
  unfold accepted rate
  apply Span.mono_E
  intro C
  rw [completeView,expectation_map]
  conv_rhs => rw [← expectation_const (G C) (best k f C)]
  apply Span.mono_E
  intro X
  change (if passes k f C X then (1:ℝ) else 0) ≤ best k f C
  by_cases h : passes k f C X
  · simp [best,h,selects k f C X h]
  rw [ite_eq_right h,best]
  split <;> norm_num

theorem projected_bound :
    jointSuccess k f ≤ expectation (projected k) (best k f) := by
  simp only [jointSuccess,projected,Span.bind_E,expectation_pure]
  apply Span.mono_E
  intro H
  rw [expectation_congr_evalDist (operational k),expectation_congr_evalDist (operational k),
    expectation_map,expectation_map]
  apply Span.mono_E
  intro y
  rw [if_congr (solves_iff k H (display k y) _) rfl rfl]
  split
  next h =>
    have hp : passes k f (matrix k H (display k y)) y.2 := by
      unfold passes display
      rw [own]
      exact h
    rw [best,ite_eq_left (selects k f _ _ hp)]
  rw [best]
  split <;> norm_num

noncomputable def hit (C : Columns k) : ProbComp Bool :=
  pure (decide (passes k f C (selectDraft k f C)))

theorem hit_eq (P : ProbComp (Columns k)) :
    Pr[= true | P >>= hit k f].toReal = expectation P (best k f) := by
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext C
  by_cases h : passes k f C (selectDraft k f C) <;> simp [hit,best,h]

theorem selection_bound (hk : 3 ≤ k) :
    jointSuccess k f ≤ accepted k f (completeView k (exhaustive k f)) +
      ((1/2:ℝ)^k / 2 + (1/2:ℝ)^k) := by
  have he := Correction.Affine.Rigidity.Public.Rows.Projection.finite k (hit k f)
  rw [ProbComp.boolDistAdvantage,hit_eq,hit_eq] at he
  rw [best_eq]
  apply (projected_bound k f).trans
  apply sub_le_iff_le_add'.mp
  exact (le_abs_self _).trans (he.trans (add_le_add
    (div_le_div_of_nonneg_right (exponential k _ (entropy k hk).1) (by norm_num))
    (exponential k _ (entropy k hk).2)))

theorem preserves_of_selection {allowed : SolverFamily → Prop}
    (h : ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      allowed (fun j ↦ solveUniform j (F j) (completeView j (exhaustive j (F j))))) :
    Preserves allowed := by
  apply preserves_of_drafts
  intro B F hf
  refine ⟨1,fun j ↦ exhaustive j (F j),fun j ↦ (1/2:ℝ)^j + (1/2:ℝ)^j,h B F hf,
    negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible,?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  simp only [Polynomial.eval_one,Nat.cast_one,one_mul]
  exact (selection_bound j (F j) hj).trans (add_le_add le_rfl
    (add_le_add (div_le_self (by positivity) (by norm_num)) le_rfl))

/-- Unrestricted search, with a quantitative bound independent of the circuit size. -/
noncomputable def search : Columns k → ProbComp (Solution k) :=
  solveUniform k f (completeView k (exhaustive k f))

theorem search_bound (hk : 3 ≤ k) :
    jointSuccess k f ≤ successOn k (search k f) ($ᵗ Columns k) +
      5 / 2 * (1/2:ℝ)^k := by
  have h := selection_bound k f hk
  rw [accounting] at h
  unfold search
  linarith only [h,loss_small k f (exhaustive k f) hk]

theorem search_of_failure (hl : Hard dimension) (hc : ¬Circular) :
    ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (successOn j (search j (F j)) ($ᵗ Columns j))) := by
  let allowed : SolverFamily → Prop := fun S ↦
    ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) ∧
      S = fun j ↦ search j (F j)
  have hp : Preserves allowed :=
    preserves_of_selection (fun B F hf ↦ ⟨B,F,hf,rfl⟩)
  obtain ⟨_,⟨B,F,hf,rfl⟩,hn⟩ := uniform_of_failure hl hp hc
  exact ⟨B,F,hf,hn⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
