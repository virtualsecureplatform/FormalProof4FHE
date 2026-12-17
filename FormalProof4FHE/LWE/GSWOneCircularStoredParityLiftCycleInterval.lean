import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleSecurity

/-! # Finite interval averaging for unit translations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Interval
variable {X : Type} [AddCommGroup X] [Fintype X] (L : ℕ) [NeZero L]

theorem boundary (G : ℕ → ℝ) (h : ∀ t, |G t| ≤ 2) :
    |expectation ($ᵗ Fin L) (fun t ↦ G (t.val+1)) -
      expectation ($ᵗ Fin L) (fun t ↦ G t.val)| ≤ 4 / (L:ℝ) := by
  rw [← SquaredBias.expectation_sub,SquaredBias.expectation_uniform_eq_sum_div,
    Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun i ↦ G (i+1) - G i),
    Finset.sum_range_sub,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [h L,h 0]))
    (Nat.cast_nonneg _)

omit [Fintype X] in
theorem march (F : X → ℝ) (v : X) {δ : ℝ}
    (h : ∀ z, |F (z+v) - F z| ≤ δ) (x : X) (m : ℕ) :
    |F (x + m • v) - F x| ≤ m * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_ * δ)]
    exact (abs_sub_le _ (F (x + m • v)) _).trans (add_le_add (h _) ih)

variable {ι : Type} (v : ι → X) (F : X → ℝ) {δ : ℝ}

theorem smooth (hd : 0 ≤ δ) (h : ∀ i z, |F (z+v i) - F z| ≤ δ) (S : Finset ι) :
    ∃ p : ProbComp X,
      (∀ x, |expectation p (fun z ↦ F (x+z)) - F x| ≤ S.card * ((L:ℝ)*δ)) ∧
      ∀ i ∈ S, ∀ G : X → ℝ, (∀ x, |G x| ≤ 2) →
        |expectation p (fun z ↦ G (z + v i)) - expectation p G| ≤ 4 / (L:ℝ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨pure 0,by simp [expectation_pure],by simp⟩
  | @insert i S hi ih =>
    obtain ⟨p,hp,hg⟩ := ih
    refine ⟨(do let z ← p; let t ← $ᵗ Fin L; pure (z + t.val • v i)),?_,?_⟩
    · intro x
      simp only [Span.bind_E,expectation_pure,Finset.card_insert_of_notMem hi,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * (_ * δ))]
      apply (abs_sub_le _ (expectation p (fun z ↦ F (x+z))) _).trans
      refine add_le_add ?_ (hp x)
      rw [← SquaredBias.expectation_sub]
      apply bounded
      intro z
      rw [← expectation_const ($ᵗ Fin L) (F (x+z)),← SquaredBias.expectation_sub]
      apply bounded
      intro t
      rw [← add_assoc]
      exact (march F _ (h i) _ _).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr t.isLt.le) hd)
    intro j hj G hG
    simp only [Span.bind_E,expectation_pure]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [← SquaredBias.expectation_sub]
      apply bounded
      intro z
      simpa only [succ_nsmul,add_assoc] using
        boundary L (fun t ↦ G (z + t • v j)) (fun _ ↦ hG _)
    rw [Public.swap,Public.swap p,← SquaredBias.expectation_sub]
    apply bounded
    intro t
    simp only [add_right_comm _ (t.val • v i)]
    exact hg j hj (fun z ↦ G (z + t.val • v i)) (fun _ ↦ hG _)

omit [Fintype X] in
theorem telescope (S : Finset ι) (x : X)
    (h : ∀ i ∈ S, ∀ z, |F (z+v i) - F z| ≤ δ) :
    |F (x + ∑ i ∈ S, v i) - F x| ≤ S.card * δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,add_comm (v i),← add_assoc,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * δ)]
    exact (abs_sub_le _ (F (x + ∑ j ∈ S, v j)) _).trans
      (add_le_add (h i (by simp) _) (ih (fun j hj ↦ h j (by simp [hj]))))

end Interval

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
