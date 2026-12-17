import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLocalStrategy

/-! # Locally consistent inputs with no approximate global witness -/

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

variable {n : ℕ}

variable {d : ℕ} (Q : Questions k n) (F : System k → Bool) (X : System k)

def strategyGap (d : ℕ) :=
  localStrategy k Q F X d ∧ ¬fragment k (narrowPrecision k) (fragmentSize k) X

theorem gap_mass (d : ℕ) :
    uniformMass k {Y₁ | ¬strategyGap k Q F Y₁ d} ≤
      1 - uniformMean k (caseCover k (questionCases k Q F d)) +
      uniformMass k {Y₁ | fragment k (narrowPrecision k) (fragmentSize k) Y₁} := by
  refine le_trans ?_ (add_le_add (strategy_mass k Q F d) le_rfl)
  unfold uniformMass
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro Y₁ _
  by_cases h : localStrategy k Q F Y₁ d <;>
    by_cases he : fragment k (narrowPrecision k) (fragmentSize k) Y₁ <;>
    simp [strategyGap,h,he]

theorem gap_global (hf : soundTest k F (narrowPrecision k)) (hg : strategyGap k Q F X d)
    (e : Fin (fragmentSize k) ↪ Edge k) (Y₁ : System k) (hy : F Y₁ = true) :
    ¬agreesOnRows k e X Y₁ := by
  intro ha
  obtain ⟨s,hs⟩ := hf Y₁ hy
  apply hg.2
  refine ⟨s,e,fun j ↦ ?_⟩
  unfold closeRow
  rw [ha j s]
  exact close_of_consistent k _ s Y₁ hs _
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem strategy_gap_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ (L : Polynomial ℕ) (d : ℕ), ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) ∧ soundTest i F (narrowPrecision i) ∧
        ∀ U : Questions i (L.eval i),
          uniformMass i {Y₁ | ¬strategyGap i U F Y₁ d} ≤ ε i := by
  obtain ⟨J,hJ⟩ := dense_covers_of_failure hl hn
  refine ⟨J,fun L d ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := hJ (strategyCost L d)
  refine ⟨_,negligible_ofReal_add hε collision_small,?_⟩
  apply (hs.and_eventually fragment_rare).mono
  rintro i ⟨⟨F,hF,hf,_,hg⟩,hu⟩
  refine ⟨F,hF,hf,?_⟩
  intro U
  refine (gap_mass i U F d).trans (add_le_add (hg _ (case_cover i _)
    (strategy_gates i U F L rfl d)) ?_)
  exact hu.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem circular_of_local_strategies (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ (L Q : Polynomial ℕ) (d : ℕ),
      ∀ᶠ i in atTop, ∀ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) → soundTest i F (narrowPrecision i) →
        ∃ U : Questions i (L.eval i),
          1 ≤ ((Q.eval i : ℕ):ℝ) * uniformMass i {Y₁ | ¬strategyGap i U F Y₁ d}) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := strategy_gap_of_failure hl hn
  obtain ⟨L,Q,d,hQ⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ L d
  obtain ⟨i,⟨F,hF,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hQ.and (eventually_small (scaled Q hε)))).exists
  obtain ⟨a,ha⟩ := ht F hF hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr a) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
