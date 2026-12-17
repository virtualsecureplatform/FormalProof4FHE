import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstCompletion

/-! # Consistency for arbitrary adaptive reconstruction of a stored view -/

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

abbrev Draft (j : ℕ) := Columns j → ProbComp (Batch j)
variable (f : Guess k) (G : Draft k)

def finish (C : Columns k) (X : Batch k) : View k :=
  storeTranscript (native k) (Lift.rebuild k (Lift.sections k) C X)

def completeView : Completion k := fun C ↦ finish k C <$> G C

def seedOf (C : Columns k) := ((combine k).symm C).1

theorem finish_eq (C : Columns k) (X : Batch k)
    (hh : Tensor.Difference.coversAll (seedOf k C)) :
    matrix k (seedOf k C) (finish k C X) = C := by
  obtain ⟨⟨H,A,b⟩,rfl⟩ := (combine k).surjective C
  change Tensor.Difference.coversAll H at hh
  change matrix k H (finish k (pack k H A b) X) = pack k H A b
  rw [matrix,finish,readView_storeTranscript]
  exact congrArg (fun Y : Lift.Image k ↦ pack k H Y.1 Y.2)
    (Lift.rebuild_eq k H hh A b X)

def badSeed (C : Columns k) := ¬ Tensor.Difference.coversAll (seedOf k C)

theorem loss_bound :
    lost k f (completeView k G) ≤
      expectation ($ᵗ Columns k) (fun C ↦ if badSeed k C then (1:ℝ) else 0) := by
  unfold lost rate
  apply Span.mono_E
  intro C
  rw [completeView,expectation_map]
  conv_rhs => rw [← expectation_const (G C) (if badSeed k C then (1:ℝ) else 0)]
  apply Span.mono_E
  intro X
  by_cases h : badSeed k C
  · rw [ite_eq_left h]
    split <;> norm_num
  rw [ite_eq_right h]
  have he := Correction.Affine.Rigidity.Public.Rows.Projection.kernel k
    (seedOf k C) (finish k C X) (f (finish k C X))
  rw [finish_eq k C X (not_not.mp h)] at he
  simp [he]

theorem badSeed_small (hk : 3 ≤ k) :
    expectation ($ᵗ Columns k) (fun C ↦ if badSeed k C then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  let bad := fun H : HSeed k ↦ ¬ Tensor.Difference.coversAll H
  have hb : Pr[bad | $ᵗ HSeed k].toReal ≤ Real.sqrt ((modulus k:ℝ)^depth k / 2^rows k) := by
    simpa only [Reduced,Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
      Tensor.Difference.failure bad (fun _ h hn ↦ hn h)
  have he : Pr[bad | $ᵗ HSeed k].toReal =
      expectation ($ᵗ HSeed k) (fun H ↦ if bad H then (1:ℝ) else 0) := by
    rw [probEvent_eq_sum_fintype_ite,ENNReal.toReal_sum]
    · unfold expectation
      apply Finset.sum_congr rfl
      intro H _
      by_cases hh : bad H <;> simp [hh]
    intro H _
    split
    · exact probOutput_ne_top
    · exact ENNReal.zero_ne_top
  refine le_trans ?_ (hb.trans (exponential k _ (entropy k hk).2))
  rw [he,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← Fintype.expect_equiv (combine k) (fun x ↦ if bad x.1 then (1:ℝ) else 0)
    (fun C ↦ if badSeed k C then (1:ℝ) else 0) (fun x ↦ by simp [badSeed,seedOf,bad])]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply le_of_eq
  apply Finset.expect_congr rfl
  intro i _
  exact Finset.expect_const (Finset.univ_nonempty (α := Block k × Reduced k))
    (if bad i then (1:ℝ) else 0)

theorem loss_small (hk : 3 ≤ k) : lost k f (completeView k G) ≤ (1/2:ℝ)^k :=
  (loss_bound k f G).trans (badSeed_small k hk)

theorem loss_negligible (F : ∀ j, Guess j) (D : ∀ j, Draft j) :
    negligible (fun j ↦ ENNReal.ofReal (lost j (F j) (completeView j (D j)))) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (loss_small j _ _ hj)

theorem sections_zero (H : HSeed k) : Lift.sections k H 0 = 0 := by
  have he : Lift.extend k H 0 = 0 := by
    funext i
    simp [Lift.extend,Lift.liftVector]
  apply Prod.ext
  · ext i j
    exact congrFun he j
  exact he

theorem finish_fixed (C : Columns k) (X : Batch k)
    (h : Lift.project k (seedOf k C) X = ((combine k).symm C).2) :
    finish k C X = storeTranscript (native k) (p := publicSamples k) X := by
  unfold seedOf at h
  simp only [finish,Lift.rebuild,Lift.adjust,h,sub_self,sections_zero,add_zero]

theorem outside (C : Columns k) (X : Batch k) (i : Fin (count k))
    (hi : rows k ≤ i.val) :
    (raw k (finish k C X)).2 i = X.2 i ∧
    ∀ j, (raw k (finish k C X)).1 j i = X.1 j i := by
  simp [raw,finish,readView_storeTranscript,Lift.rebuild,Lift.adjust,
    Lift.sections,Lift.extend,Nat.not_lt.mpr hi]

theorem preserves_of_drafts {allowed : SolverFamily → Prop}
    (h : ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∃ (Q : Polynomial ℕ) (D : ∀ j, Draft j) (δ : ℕ → ℝ),
        allowed (fun j ↦ solveUniform j (F j) (completeView j (D j))) ∧
        negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
        ∀ᶠ j in Filter.atTop, jointSuccess j (F j) ≤
          ((Q.eval j : ℕ) : ℝ) * accepted j (F j) (completeView j (D j)) + δ j) :
    Preserves allowed := by
  intro B F hf
  obtain ⟨Q,D,δ,ha,hd,hs⟩ := h B F hf
  exact ⟨Q,fun j ↦ completeView j (D j),δ,ha,hd,loss_negligible F D,hs⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
