import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAssembly

/-! # Adaptive branches and partial agreement from assemblies -/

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

theorem assembly_ask {p : AnswerSlots n d} {U : Set (Fin n)}
    (j : Fin (d+1)) (hj : p j = none) (i : Fin n)
    (h : ∀ v, Assembly k Q F X d (Function.update p j (some (i,v))) U) :
    Assembly k Q F X d p U := by
  refine .split ?_ (h false) (h true) ?_
  · intro Y₁ t ht
    have ha : answers k Q (Function.update p j (some (i,Q.ask i Y₁ t))) Y₁ t := by
      intro r u v he
      by_cases hr : r = j
      · subst r
        simp at he
        obtain ⟨rfl,rfl⟩ := he
        rfl
      rw [Function.update_of_ne hr] at he
      exact ht.2 r u v he
    cases hv : Q.ask i Y₁ t
    · exact .inl (hv ▸ ha)
    exact .inr (hv ▸ ha)
  intro Y₁ t _ _ ha r u v he
  have hr : r ≠ j := by rintro rfl; simp [hj] at he
  rcases ha with ha|ha <;> exact ha r u v (by rw [Function.update_of_ne hr,he])

theorem assembly_bit (d : ℕ) (i : Fin n) (hv : Q.visible i) :
    Assembly k Q F X d (fun _ ↦ none) {i} := by
  apply assembly_ask k Q F X 0 rfl i
  intro v
  apply Assembly.leaf
  rintro _ rfl
  exact ⟨hv,0,v,Function.update_self ..⟩

/-- A hidden Boolean question may determine which public bit contradicts
acceptance. Even one slot suffices, and the question can depend on X. -/
theorem assembly_two_conflicts (d : ℕ) (U : Set (Fin n)) (i : Fin n)
    (h : ∀ v, ∃ j, Q.visible j ∧ ∀ Y₁ t, F (labelInput k t Y₁) = true →
      Q.ask i Y₁ t = v → Q.read j Y₁ ≠ Q.read j X) :
    Assembly k Q F X d (fun _ ↦ none) U := by
  apply assembly_ask k Q F X 0 rfl i
  intro v
  obtain ⟨j,vi,hc⟩ := h v
  apply Assembly.conflict U j vi
  intro Y₁ t ht
  exact hc _ _ ht.1 (ht.2 0 i v (Function.update_self ..))

def assembledRows (d : ℕ) :=
  ∃ (U : Set (Fin n)) (e : Fin (fragmentSize k) ↪ Edge k),
    Assembly k Q F X d (fun _ ↦ none) U ∧
      ∀ Y₁, readsLike k Q X U Y₁ → agreesOnRows k e X Y₁

theorem assembly_excludes_gap (hk : 1 ≤ k) (hf : soundTest k F (narrowPrecision k))
    (h : assembledRows k Q F X d) : ¬strategyGap k Q F X d := by
  intro hg
  obtain ⟨U,e,ha,he⟩ := h
  obtain ⟨Y₁,t,ht,hr⟩ := assembled k Q F X ha hg.1
  apply gap_global k Q F X hf hg e _ ht
  intro j s
  rw [he Y₁ hr j s]
  simp only [rowResidue,residual,labelInput,shiftRows,map_sub]
  split <;> simp [folded_half k hk]

theorem circular_of_assemblies (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ (L P : Polynomial ℕ) (d : ℕ),
      ∀ᶠ i in atTop, ∀ G : System i → Bool,
        Builds (systemWires i) {G} (J.eval i) → soundTest i G (narrowPrecision i) →
        ∃ U : Questions i (L.eval i),
          1 ≤ ((P.eval i : ℕ):ℝ) * uniformMass i {Y₁ | assembledRows i U G Y₁ d}) :
    Circular := by
  apply circular_of_local_strategies hl
  intro J
  obtain ⟨L,P,r,hr⟩ := h J
  refine ⟨L,P,r,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with i ht hk
  intro G hG hf
  obtain ⟨U,hu⟩ := ht G hG hf
  refine ⟨U,hu.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  apply Finset.expect_le_expect
  intro Y₁ _
  by_cases ha : assembledRows i U G Y₁ r
  · simp [ha,assembly_excludes_gap i U G Y₁ hk hf ha]
  simp only [Set.mem_ofPred_eq,ha,↓reduceIte]
  split <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
