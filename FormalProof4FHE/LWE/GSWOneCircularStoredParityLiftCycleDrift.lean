import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleUnitBound

/-! # From a hidden unit step to each specified unit step -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Drift
variable {X B : Type} [AddCommGroup X] [Fintype X] [Fintype B] [Nonempty B]
    (T : B → X) (F : X → ℝ) {ε : ℝ}

noncomputable def drift (x : X) := (𝔼 b : B, F (x + T b)) - F x

omit [Fintype X] in
theorem curvature (h : ∀ x, |drift T F x| ≤ ε)
    (b : B) (m : ℕ) (x : X)
    (hx : ∀ z, F (z + m • T b) - F z ≤ F (x + m • T b) - F x) :
    2 * (F (x + m • T b) - F x) ≤
      F (x + m • T b + T b) - F x + (F (x + m • T b) - F (x + T b)) +
        Fintype.card B * (ε+ε) := by
  let y := x + m • T b
  let g := fun i ↦ (F y - F x) - (F (y + T i) - F (x + T i))
  have hg (i) (_ : i ∈ Finset.univ) : 0 ≤ g i := by
    unfold g y
    rw [add_right_comm x]
    exact sub_nonneg.mpr (hx _)
  have he : (𝔼 i, g i) = drift T F x - drift T F y := by
    unfold g drift
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
      Finset.expect_sub_distrib]
    ring
  rw [Fintype.expect_eq_sum_div_card] at he
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card B)).mp
    (he.le.trans (show drift T F x - drift T F y ≤ ε+ε by
      linarith [(abs_le.mp (h x)).2,(abs_le.mp (h y)).1]))
  change (∑ i, g i) ≤ _ at hh
  have hw : g b ≤ _ := (Finset.single_le_sum hg (Finset.mem_univ b)).trans hh
  unfold g y at hw
  linarith only [hw]

theorem slope (h : ∀ x, |drift T F x| ≤ ε)
    (b : B) (x : X) (m : ℕ) :
    ∃ z, (m:ℝ) * (F (x + T b) - F x) -
        (m:ℝ)^2 * (Fintype.card B * ε) ≤ F (z + m • T b) - F z := by
  let d := F (x + T b) - F x
  let c := (Fintype.card B:ℝ) * ε
  let M := fun (n : ℕ) (z : X) ↦ F (z + n • T b) - F z
  choose a _ ha using fun n ↦ Finset.exists_max_image Finset.univ (M n) Finset.univ_nonempty
  let A := fun n ↦ M n (a n)
  have hz : A 0 = 0 := by simp [A,M]
  have hd (n : ℕ) : d - 2*(n:ℝ)*c ≤ A (n+1) - A n := by
    induction n with
    | zero =>
      rw [hz]
      simpa [d,A,M] using ha 1 x (Finset.mem_univ _)
    | succ n ih =>
      let u := a (n+1)
      have ht := curvature T F h b (n+1) u (fun z ↦ ha _ z (Finset.mem_univ _))
      have hu : F (u + (n+1) • T b + T b) - F u ≤ A (n+1+1) := by
        rw [add_assoc,← succ_nsmul]
        exact ha (n+1+1) u (Finset.mem_univ _)
      have hv : F (u + (n+1) • T b) - F (u + T b) ≤ A n := by
        rw [succ_nsmul,← add_assoc,add_right_comm]
        exact ha n _ (Finset.mem_univ _)
      change 2 * A (n+1) ≤ _ at ht
      rw [Nat.cast_succ]
      unfold c at *
      linarith only [ht,hu,hv,ih]
  refine ⟨a m,?_⟩
  change (m:ℝ)*d - (m:ℝ)^2 * c ≤ A m
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (h x))
  induction m with
  | zero => simp [hz]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [hd n,ih,hc]

theorem gradient (h : ∀ x, |drift T F x| ≤ ε) (hf : ∀ x, |F x| ≤ 2)
    (b : B) (x : X) (m : ℕ) (hm : 0 < m) :
    |F (x + T b) - F x| ≤ (m:ℝ) * (Fintype.card B * ε) + 4 / (m:ℝ) := by
  have hv (G : X → ℝ) (hg : ∀ z, |drift T G z| ≤ ε) (hu : ∀ z, |G z| ≤ 2) :
      G (x + T b) - G x ≤ (m:ℝ) * (Fintype.card B * ε) + 4 / (m:ℝ) := by
    obtain ⟨z,hz⟩ := slope T G hg b x m
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith [(abs_le.mp (hu (z + m • T b))).2,(abs_le.mp (hu z)).1]
  rw [abs_le]
  refine ⟨?_,hv F h hf⟩
  have hg (z) : |drift T (fun a ↦ -F a) z| ≤ ε := by
    simpa only [drift,Finset.expect_neg_distrib,neg_sub_neg,abs_sub_comm (F z)] using h z
  have ht := hv _ hg (fun z ↦ by simpa using hf z)
  linarith

end Drift

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
