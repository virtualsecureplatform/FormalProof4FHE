import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveFiber

/-! # Large sets of individually recoverable secrets sharing a code -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment

section Counting

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (c : X → Y) (p : X → ℝ) (ε : ℝ) (m : ℕ)

noncomputable def members (y : Y) :=
  Finset.univ.filter fun x ↦ c x = y ∧ ε ≤ p x

def crowded (x : X) : Prop :=
  ε ≤ p x ∧ m ≤ (members c p ε (c x)).card

noncomputable def rare :=
  Finset.univ.filter fun x ↦ ε ≤ p x ∧ (members c p ε (c x)).card < m

omit [Nonempty X] in
theorem rare_card : (rare c p ε m).card ≤ Fintype.card Y * m := by
  let A := fun y ↦ if (members c p ε y).card < m then members c p ε y else ∅
  have h : rare c p ε m ⊆ Finset.univ.biUnion A := by
    intro x hx
    obtain ⟨_,hp,hs⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_biUnion.mpr ⟨c x,Finset.mem_univ _,?_⟩
    simpa only [A,ite_eq_left hs] using
      (show x ∈ members c p ε (c x) from Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hp⟩)
  have ha (y) : (A y).card ≤ m := by
    unfold A
    split
    · omega
    simp
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun y _ ↦ ha y)

noncomputable def fraction :=
  𝔼 x, if crowded c p ε m x then (1:ℝ) else 0

theorem crowd_bounds (he : 0 ≤ ε) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ε * fraction c p ε m ≤ (𝔼 x, p x) ∧
    (𝔼 x, p x) ≤ fraction c p ε m + ε +
      (Fintype.card Y : ℝ) * m / Fintype.card X := by
  constructor
  · rw [fraction,Finset.mul_expect]
    apply Finset.expect_le_expect
    intro x _
    split
    next h => simpa using h.1
    simpa using (hp x).1
  have h : (𝔼 x, if x ∈ rare c p ε m then (1:ℝ) else 0) ≤
      (Fintype.card Y : ℝ) * m / Fintype.card X := by
    rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast rare_card c p ε m) (by positivity)
  refine le_trans ?_ (add_le_add le_rfl h)
  unfold fraction
  conv_rhs => lhs; rhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := X)) ε]
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  simp only [rare,Finset.mem_filter,Finset.mem_univ,true_and,crowded]
  have := (hp x).2
  split_ifs <;> grind

end Counting

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
