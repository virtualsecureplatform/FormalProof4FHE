import FormalProof4FHE.LWE.GSWOneCircularDiscClipErasure

/-! # Selecting draws with a variable radius -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscPacking
open scoped ComplexConjugate
open DiscClip (Arc slack)
open PhaseClipping (flag cost union_bound flag_nonneg cross)
open PhasePacking (fee fee_mono Apart swap residue rotate contract)
open PhasePacking (mixed product_le)
open PhasePacking (bound_cross row price)

/-! ## Selecting draws with a pointwise cost -/

section
variable {X G I U : Type}
local notation "Batch" => X → G → I → ℂ
local notation "Seed" => X → G → I → U
local notation "Trial" => X × (G → I → ℂ)

def Select (φ : U → ℂ) (x : Seed) (v : Batch) :=
  ∀ t g i, v t g i = 0 ∨ v t g i = φ (x t g i)

noncomputable def radii (θ : ℝ) (Q : ℕ) (v : Batch) (t : X) (g : G) (i : I) :=
  slack Q θ + θ*‖v t g i‖

def Small (v : Batch) (R : X → G → I → ℝ) (z : Trial) :=
  ∀ g i, ‖v z.1 g i‖ ≤ 1 ∧ ‖z.2 g i‖ ≤ R z.1 g i ∧ R z.1 g i ≤ 1

theorem two {v : Batch} {R : X → G → I → ℝ} {z : Trial} (hb : Small v R z)
    (g : G) (i : I) : ‖residue v z g i‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  obtain ⟨h₁,h₂,h₃⟩ := hb g i
  linarith only [h₁,h₂,h₃]

variable [Fintype I] [Fintype X] [Fintype G] [DecidableEq I] [Nonempty I]

def Marginal [Fintype U] (x : Seed) :=
  ∀ g (f : (I → U) → ℝ), (𝔼 t, f (x t g)) = 𝔼 y, f y

theorem select_new [Fintype U] [Nonempty U] {φ : U → ℂ} {θ : ℝ} (ha : Arc φ θ)
    {x : Seed} {v : Batch} (hx : Marginal x) (hv : Select φ x v)
    {D m : ℕ} (hD : 0 < D) (z : Fin m → Trial) (hz : ∀ j, Small v (radii θ (Fintype.card U) v) (z j))
    {p : X → Prop} (hp : fee (Fintype.card G) (Fintype.card I) D m < 𝔼 t, flag (p t)) :
    ∃ y : Trial, p y.1 ∧ Small v (radii θ (Fintype.card U) v) y ∧ ∀ j, Apart v D y (z j) := by
  let u : G → Fin m → I → ℂ := fun g j ↦ residue v (z j) g
  have hu (g : G) (j : Fin m) (i : I) : ‖u g j i‖ ≤ 2 := two (hz j) g i
  let bad := fun t g ↦ ¬ DiscClip.Safe φ θ D (u g) (x t g)
  have h (g : G) : (𝔼 t, flag (bad t g)) ≤ cost (Fintype.card I) D (2*m) := by
    unfold bad
    rw [hx g (fun y ↦ flag (¬ DiscClip.Safe φ θ D (u g) y))]
    simpa using DiscClip.failure ha hD (hu g)
  have he : ∃ t, p t ∧ ∀ g, DiscClip.Safe φ θ D (u g) (x t g) := by
    by_contra! hh
    apply hp.not_ge
    refine (Finset.expect_le_expect ?_).trans (union_bound h)
    intro t _
    by_cases ht : p t
    · have hn : ∃ g, bad t g := hh t ht
      simp [flag,ht,hn]
    · rw [show flag (p t) = 0 by simp [flag,ht]]
      exact flag_nonneg _
  obtain ⟨t,ht,he⟩ := he
  have hs (g i) : v t g i = 0 ∧ ‖v t g i‖ = 0 ∨ v t g i = φ (x t g i) ∧ ‖v t g i‖ = 1 := by
    rcases hv t g i with h|h
    · exact Or.inl ⟨h,by simp [h]⟩
    · exact Or.inr ⟨h,by rw [h,ha.unit]⟩
  choose b hb using fun g ↦ DiscClip.erase ha hD (hu g) (he g) (hs g)
  refine ⟨(t,b),ht,?_,fun j g ↦ (hb g).2 j⟩
  intro g i
  have hu := (hb g).1 i
  refine ⟨(hs g i).elim (fun h ↦ h.2.le.trans zero_le_one) (fun h ↦ h.2.le),hu,?_⟩
  unfold radii
  dsimp only
  have hl := DiscClip.slack_range (Fintype.card_pos (α := U)) ha.lt.le
  rcases hs g i with h|h <;> rw [h.2] <;> linarith [ha.nonneg]

end

/-! ## A finite selection argument for the mean score -/

section
variable {X G I U : Type}
local notation "Batch" => X → G → I → ℂ
local notation "Seed" => X → G → I → U
local notation "Trial" => X × (G → I → ℂ)

variable [Fintype I]

def Spaced (v : Batch) (R : X → G → I → ℝ) (D : ℕ) {m : ℕ} (z : Fin m → Trial) :=
  (∀ j, Small v R (z j)) ∧ ∀ j l, j ≠ l → Apart v D (z j) (z l)

theorem extend {v : Batch} {R : X → G → I → ℝ} {D m : ℕ} {z : Fin m → Trial} (hz : Spaced v R D z)
    {y : Trial} (hy : Small v R y) (ha : ∀ j, Apart v D y (z j)) :
    Spaced v R D (Fin.cons y z) := by
  constructor
  · intro j
    cases j using Fin.cases
    · exact hy
    · exact hz.1 _
  intro j l h
  cases j using Fin.cases <;> cases l using Fin.cases
  · exact (h rfl).elim
  · exact ha _
  · exact swap (ha _)
  · exact hz.2 _ _ fun he ↦ h (congrArg Fin.succ he)

variable [Fintype X] [Fintype G] [DecidableEq I] [Nonempty I]

variable [Fintype U] [Nonempty U] {φ : U → ℂ} {θ : ℝ} (ha : Arc φ θ)

include ha in
theorem many {x : Seed} {v : Batch} (hx : Marginal x) (hv : Select φ x v)
    {D : ℕ} (hD : 0 < D) (m : ℕ) {p : X → Prop}
    (hp : fee (Fintype.card G) (Fintype.card I) D m < 𝔼 t, flag (p t)) :
    ∃ z : Fin m → Trial, Spaced v (radii θ (Fintype.card U) v) D z ∧ ∀ j, p (z j).1 := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0,⟨fun j ↦ j.elim0,fun j ↦ j.elim0⟩,fun j ↦ j.elim0⟩
  | succ m ih =>
    have h := lt_of_le_of_lt (fee_mono _ _ _ (Nat.le_succ m)) hp
    obtain ⟨z,hz,ht⟩ := ih h
    obtain ⟨y,hy,hb,ha⟩ := select_new ha hx hv hD z hz.1 h
    refine ⟨Fin.cons y z,extend hz hb ha,fun j ↦ ?_⟩
    cases j using Fin.cases
    · exact hy
    · exact ht _

variable [Nonempty X]

include ha in
theorem scalar {x : Seed} {v : Batch} (hx : Marginal x) (hv : Select φ x v)
    {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {F : X → ℝ} (hf : ∀ t, F t ≤ 1)
    {B : ℝ} (hb : 0 ≤ B)
    (hz : ∀ z : Fin m → Trial, Spaced v (radii θ (Fintype.card U) v) D z → (𝔼 j, F (z j).1) ≤ B) :
    (𝔼 t, F t) ≤ B + fee (Fintype.card G) (Fintype.card I) D m := by
  let : NeZero m := ⟨hm.ne'⟩
  have hp : (𝔼 t, flag (B < F t)) ≤ fee (Fintype.card G) (Fintype.card I) D m := by
    by_contra! hh
    obtain ⟨z,ha,hg⟩ := many ha hx hv hD m (p := fun t ↦ B < F t) hh
    exact (hz z ha).not_gt (Finset.lt_expect (fun j _ ↦ (hg j).le)
      ⟨0,Finset.mem_univ _,hg 0⟩)
  have hi (t : X) : F t ≤ B + flag (B < F t) := by
    unfold flag
    split
    · exact (hf t).trans (le_add_of_nonneg_left hb)
    · linarith
  refine (Finset.expect_le_expect fun t _ ↦ hi t).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl hp

include ha in
theorem transfer {x : Seed} {v : Batch} (hx : Marginal x) (hv : Select φ x v)
    {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {F : X → ℂ} (hf : ∀ t, ‖F t‖ ≤ 1)
    {B : ℝ} (hb : 0 ≤ B) {A : X → ℝ} (hA : ∀ t, 0 ≤ A t)
    (hz : ∀ z : Fin m → Trial, Spaced v (radii θ (Fintype.card U) v) D z →
      ‖𝔼 j, F (z j).1‖ ≤ (𝔼 j, A (z j).1) + B) :
    ‖𝔼 t, F t‖ ≤ (𝔼 t, A t) + (B + fee (Fintype.card G) (Fintype.card I) D m) := by
  obtain ⟨u,hu,h⟩ := rotate (𝔼 t, F t)
  rw [← h, Finset.expect_mul,Complex.re_expect,add_comm,← sub_le_iff_le_add,
    ← Finset.expect_sub_distrib]
  refine scalar ha hx hv hD hm (fun t ↦
    (sub_le_self _ (hA t)).trans ((contract _ hu).trans (hf t))) hb ?_
  intro z hd
  rw [Finset.expect_sub_distrib,← Complex.re_expect,← Finset.expect_mul,sub_le_iff_le_add,
    add_comm B]
  exact (contract _ hu).trans (hz _ hd)

end

/-! ## Decay from the correlations of the residuals -/

section
variable {X G I : Type} [DecidableEq G] [Fintype I] [Nonempty I]
variable {v : X → G → I → ℂ} {R : X → G → I → ℝ} {D m : ℕ}
    {z : Fin m → X × (G → I → ℂ)} (hz : Spaced v R D z)

omit [Nonempty I] in
include hz in
theorem mixed_bound (j : Fin m) (H : Finset G) (g : G) (i : I) :
    ‖mixed v (z j) H g i‖ ≤ 2 := by
  unfold mixed
  split
  · exact two (hz.1 _) _ _
  · exact ((hz.1 j g i).2.1.trans (hz.1 j g i).2.2).trans (by norm_num)

variable [Fintype G] {f : Fin m → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1)

include hz hf in
theorem diagonal (j : Fin m) (H : Finset G) :
    ‖𝔼 a, row (mixed v (z j) H) (f j) a *
      conj (row (mixed v (z j) H) (f j) a)‖ ≤ 4^(Fintype.card G) := by
  simpa using product_le (mixed v (z j) H) (mixed v (z j) H) (hf j) (hf j)
    (r := fun _ ↦ 4) (fun g ↦ bound_cross _ _
      (mixed_bound hz j H g) (mixed_bound hz j H g))

include hz hf in
theorem off {q : ℝ} (hq : 0 ≤ q) (hd : 14 ≤ (D:ℝ)*q) {j l : Fin m} (hne : j ≠ l)
    (H : Finset G) :
    ‖𝔼 a, row (mixed v (z j) H) (f j) a *
      conj (row (mixed v (z l) H) (f l) a)‖ ≤ 4^(Fintype.card G)*q^H.card := by
  have hd' : 0 < (D:ℝ) := lt_of_not_ge fun hn ↦ by
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hq]
  have h (g : G) :
      ‖cross (mixed v (z j) H g) (mixed v (z l) H g)‖ ≤ 4 * (if g ∈ H then q else 1) := by
    by_cases hg : g ∈ H
    · simp only [mixed,hg,ite_true]
      have hu := le_of_mul_le_mul_left ((hz.2 j l hne g).trans hd) hd'
      linarith
    simp only [hg,ite_false,mul_one]
    exact bound_cross _ _ (mixed_bound hz j H g) (mixed_bound hz l H g)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_ite_mem, Finset.univ_inter] using product_le _ _ (hf j) (hf l) h

include hz hf in
theorem decay (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q) (hd : 14 ≤ (D:ℝ)*q)
    (H : Finset G) (w : (G → I) → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) :
    ‖𝔼 j, 𝔼 a, w a * row (mixed v (z j) H) (f j) a‖ ≤
      2^(Fintype.card G) * Real.sqrt (1/(m:ℝ) + q^H.card) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let u := fun j ↦ row (mixed v (z j) H) (f j)
  let b : ℝ := 4^(Fintype.card G)
  have h (j l : Fin m) : ‖𝔼 a, u j a * conj (u l a)‖ ≤
      (if j = l then b else 0) + b*q^H.card := by
    split
    · rename_i he
      subst l
      exact (diagonal hz hf j H).trans (le_add_of_nonneg_right (by unfold b; positivity))
    · rename_i he
      rw [zero_add]
      exact off hz hf hq hd he H
  have he (j : Fin m) : (𝔼 l, ‖𝔼 a, u j a * conj (u l a)‖) ≤ b/(m:ℝ) + b*q^H.card := by
    refine (Finset.expect_le_expect fun l _ ↦ h j l).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      Finset.expect_eq_sum_div_card]
    simp
  apply le_of_sq_le_sq _ (by positivity)
  refine (price w hw u).trans ((Finset.expect_le Finset.univ_nonempty fun j _ ↦ he j).trans ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm, pow_mul]
  unfold b
  norm_num [mul_add,div_eq_mul_inv]

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscPacking
