import FormalProof4FHE.LWE.GSWOneCircularShuffleLinearFamily

/-! # Bounding a whole signed sum supported on a prescribed row set -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction Sides Extrapolate

theorem mean_bound {n : ℕ} (f : Groups n → ℝ) (M : ℝ) (hm : 0 ≤ M)
    (hf : ∀ S, |f S| ≤ M) (j : ℕ) : |mean f j| ≤ M := by
  rw [mean, abs_div, Nat.abs_cast]
  by_cases hz : n.choose j = 0
  · simpa [hz] using hm
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun S _ ↦ hf S).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Interaction.count, mul_comm]

theorem grid_bound {b : ℕ} (G : Groups b → Groups b → ℝ) (r : ℕ) (hr : 0 < r)
    (M : ℝ) (hm : 0 ≤ M) (hg : ∀ S T, |G S T| ≤ M) :
    |Sides.residual 1 r G| ≤ ((2*r+1 : ℕ) : ℝ)^2 * M := by
  have h (f : ℕ → ℝ) (u : ℝ) (hf : ∀ j, |f j| ≤ u) :
      |difference 1 r f| ≤ ((2*r+1 : ℕ) : ℝ) * u := by
    apply approximation _ _ _ 0 (by simpa using hr)
    intro i _
    simpa using hf (node 1 r i)
  rw [sq, mul_assoc]
  refine h (fun i ↦ difference 1 r (fun j ↦ mean (fun S ↦ mean (G S) j) i)) _ ?_
  intro i
  exact h _ _ fun j ↦ mean_bound _ M hm (fun S ↦ mean_bound _ M hm (hg S) j) i

variable {d b m : ℕ} (r : ℕ)
local notation "Rows" => Groups (d.choose 2)

noncomputable def cut (f : Groups (d.choose 2) → ℝ) (R A : Rows) :=
  f A * monomialAt A R

theorem on_layout (t : Layouts d b m) (f : Groups (d.choose 2) → ℝ) (R : Rows)
    (hn : 1*r^2 ≤ b) :
    project t r (cut f R) =
      Sides.residual 1 r (fun S T ↦ Color.sumOn f (masks t S T ∩ R)) := by
  symm
  refine general_survivors 1 r _ (cut f R) (touches (side t 0)) (touches (side t 1)) ?_ hn
  intro S T
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have he : monomialAt A (masks t S T ∩ R) =
      monomialAt A R * monomialAt A (masks t S T) := by
    simp only [monomialAt, Finset.subset_inter_iff]
    split_ifs <;> simp_all
  rw [he, masks, Internal.separate, cut]
  ring

theorem outside (t : Layouts d b m) (f : Groups (d.choose 2) → ℝ) (R : Rows)
    (h : ¬survives r R t) : project t r (cut f R) = 0 := by
  refine Finset.sum_eq_zero fun A ha ↦ ?_
  have hn : ¬ A ⊆ R := by
    intro hs
    have hu (i : Fin 2) : touches (side t i) A ⊆ touches (side t i) R := by
      intro j hj
      obtain ⟨c,hc,hw⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hs hc, hw⟩
    obtain ⟨h₀,h₁⟩ := (Finset.mem_filter.mp ha).2
    exact h ⟨h₀.trans (Finset.card_le_card (hu 0)), h₁.trans (Finset.card_le_card (hu 1))⟩
  simp [cut, monomialAt, hn]

variable (b m : ℕ)

theorem contraction (f : Groups (d.choose 2) → ℝ) (B R : Rows) (hs : R ⊆ B)
    (hb : 0 < b) (hm : 0 < m) (hr : 0 < r) (hn : 1*r^2 ≤ b) (hd : b*m + 4*r ≤ d)
    (M : ℝ) (hp : 0 ≤ M) (hf : ∀ U ⊆ B, |Color.sumOn f U| ≤ M) :
    |remainder b m r (cut f R)| ≤ (((2*r+1 : ℕ) : ℝ)^2 * cap b r B) * M := by
  classical
  have ho (t : Layouts d b m) (ht : t ∉ survivorsAt b m r B) :
      project t r (cut f R) = 0 := by
    apply outside
    intro h
    have hu (i : Fin 2) : touches (side t i) R ⊆ touches (side t i) B := by
      intro j hj
      obtain ⟨c,hc,hw⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hs hc, hw⟩
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.trans (Finset.card_le_card (hu 0)),
      h.2.trans (Finset.card_le_card (hu 1))⟩)
  have he (t : Layouts d b m) :
      |project t r (cut f R)| ≤ ((2*r+1 : ℕ) : ℝ)^2 * M := by
    rw [on_layout r t f R hn]
    exact grid_bound _ r hr M hp fun _ _ ↦ hf _ (Finset.inter_subset_right.trans hs)
  rw [remainder, avg, ← Finset.sum_subset (Finset.subset_univ (survivorsAt b m r B))
    (fun t _ ht ↦ ho t ht), abs_div, Nat.abs_cast, mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fraction_le b m r B hb hm hd) (by positivity))
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun t _ ↦ he t).trans ?_)) (by positivity)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

noncomputable def filtered (n : ℕ) (f : Groups (d.choose 2) → ℝ) (A : Rows) :=
  f A * weight b m r A ^ n

theorem contract_all (F : Groups (d.choose 2) → ℝ) (hf : ∀ A, |F A| ≤ 1)
    (B : Rows) (hb : 0 < b) (hm : 0 < m) (hr : 0 < r)
    (hn : 1*r^2 ≤ b) (hd : b*m + 4*r ≤ d) (n : ℕ) :
    ∀ R ⊆ B, |Color.sumOn (filtered r b m n (coeff F)) R| ≤
      (((2*r+1 : ℕ) : ℝ)^2 * cap b r B)^n := by
  induction n with
  | zero =>
    intro R _
    simp only [Color.sumOn, filtered, pow_zero, mul_one]
    rw [← Interaction.expand]
    exact hf R
  | succ n ih =>
    intro R hs
    have he : Color.sumOn (filtered r b m (n+1) (coeff F)) R =
        remainder b m r (cut (filtered r b m n (coeff F)) R) := by
      rw [expansion]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp only [filtered, cut, pow_succ]
      ring
    rw [he, pow_succ']
    exact contraction r b m _ B R hs hb hm hr hn hd _ (by unfold cap; positivity) ih

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
