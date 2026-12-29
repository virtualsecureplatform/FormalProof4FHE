import FormalProof4FHE.LWE.GSWOneCircularPhaseClippingTests

/-! # Choosing draws with small residual correlations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhasePacking
open PhaseClipping
open scoped ComplexConjugate

/-! ## Choosing another draw with small correlations -/

section
variable {X G I : Type}
local notation "Batch" => X → G → I → ℂ
local notation "Seed" => X → G → I → Fin 4
local notation "Trial" => X × (G → I → ℂ)

def Select (x : Seed) (v : Batch) :=
  ∀ t g i, v t g i = 0 ∨ v t g i = phase (x t g i)

def Small (z : Trial) := ∀ g i, ‖z.2 g i‖ ≤ radius

noncomputable def residue (v : Batch) (z : Trial) (g : G) (i : I) := v z.1 g i - z.2 g i

theorem unit {x : Seed} {v : Batch} (hv : Select x v) (t : X) (g : G) (i : I) :
    ‖v t g i‖ ≤ 1 := by
  rcases hv t g i with h | h <;> simp [h,phase_unit]

theorem two {x : Seed} {v : Batch} (hv : Select x v) {z : Trial} (hb : Small z)
    (g : G) (i : I) : ‖residue v z g i‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  linarith only [unit hv z.1 g i,hb g i,radius_lt]

variable [Fintype I]

def Apart (v : Batch) (D : ℕ) (z y : Trial) :=
  ∀ g, (D:ℝ) * ‖cross (residue v z g) (residue v y g)‖ ≤ 14

theorem swap {v : Batch} {D : ℕ} {z y : Trial} (h : Apart v D z y) : Apart v D y z := by
  intro g
  rw [cross_symm]
  exact h g

variable [Fintype X] [Fintype G] [DecidableEq I] [Nonempty I]

def Marginal (x : Seed) :=
  ∀ g (f : (I → Fin 4) → ℝ), (𝔼 t, f (x t g)) = 𝔼 y, f y

noncomputable def fee (n N D m : ℕ) : ℝ := n * cost N D (2*m)

theorem fee_pos (n N D m : ℕ) : 0 ≤ fee n N D m := by
  unfold fee cost loss
  positivity

theorem fee_mono (n N D : ℕ) {m s : ℕ} (h : m ≤ s) : fee n N D m ≤ fee n N D s := by
  unfold fee cost loss
  gcongr

theorem select_new {x : Seed} {v : Batch} (hx : Marginal x) (hv : Select x v)
    {D m : ℕ} (hD : 0 < D) (z : Fin m → Trial) (hz : ∀ j, Small (z j))
    {p : X → Prop} (hp : fee (Fintype.card G) (Fintype.card I) D m < 𝔼 t, flag (p t)) :
    ∃ y : Trial, p y.1 ∧ Small y ∧ ∀ j, Apart v D y (z j) := by
  let u : G → Fin m → I → ℂ := fun g j ↦ residue v (z j) g
  have hu (g : G) (j : Fin m) (i : I) : ‖u g j i‖ ≤ 2 := two hv (hz j) g i
  let bad := fun t g ↦ ¬ Safe D (parts (u g)) (x t g)
  have h (g : G) : (𝔼 t, flag (bad t g)) ≤ cost (Fintype.card I) D (2*m) := by
    unfold bad
    rw [hx g (fun y ↦ flag (¬ Safe D (parts (u g)) y))]
    have hw (j : Bool × Fin m) (i : I) : |parts (u g) j i| ≤ 5 :=
      (component _ _).trans ((hu g _ _).trans (by norm_num))
    simpa using failure hD hw
  have he : ∃ t, p t ∧ ∀ g, Safe D (parts (u g)) (x t g) := by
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
  choose b hb hb' using fun g ↦ erase hD (hu g) (he g) (hv t g)
  exact ⟨(t,b),ht,hb,fun j g ↦ hb' g j⟩

end

/-! ## A finite selection argument for the mean score -/

section
variable {X G I : Type}
local notation "Batch" => X → G → I → ℂ
local notation "Seed" => X → G → I → Fin 4
local notation "Trial" => X × (G → I → ℂ)

variable [Fintype I]

def Spaced (v : Batch) (D : ℕ) {m : ℕ} (z : Fin m → Trial) :=
  (∀ j, Small (z j)) ∧ ∀ j l, j ≠ l → Apart v D (z j) (z l)

theorem extend {v : Batch} {D m : ℕ} {z : Fin m → Trial} (hz : Spaced v D z)
    {y : Trial} (hy : Small y) (ha : ∀ j, Apart v D y (z j)) :
    Spaced v D (Fin.cons y z) := by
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

theorem many {x : Seed} {v : Batch} (hx : Marginal x) (hv : Select x v)
    {D : ℕ} (hD : 0 < D) (m : ℕ) {p : X → Prop}
    (hp : fee (Fintype.card G) (Fintype.card I) D m < 𝔼 t, flag (p t)) :
    ∃ z : Fin m → Trial, Spaced v D z ∧ ∀ j, p (z j).1 := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0,⟨fun j ↦ j.elim0,fun j ↦ j.elim0⟩,fun j ↦ j.elim0⟩
  | succ m ih =>
    have h := lt_of_le_of_lt (fee_mono _ _ _ (Nat.le_succ m)) hp
    obtain ⟨z,hz,ht⟩ := ih h
    obtain ⟨y,hy,hb,ha⟩ := select_new hx hv hD z hz.1 h
    refine ⟨Fin.cons y z,extend hz hb ha,fun j ↦ ?_⟩
    cases j using Fin.cases
    · exact hy
    · exact ht _

variable [Nonempty X]

theorem scalar {x : Seed} {v : Batch} (hx : Marginal x) (hv : Select x v)
    {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {F : X → ℝ} (hf : ∀ t, F t ≤ 1)
    {B : ℝ} (hb : 0 ≤ B)
    (hz : ∀ z : Fin m → Trial, Spaced v D z → (𝔼 j, F (z j).1) ≤ B) :
    (𝔼 t, F t) ≤ B + fee (Fintype.card G) (Fintype.card I) D m := by
  let : NeZero m := ⟨hm.ne'⟩
  have hp : (𝔼 t, flag (B < F t)) ≤ fee (Fintype.card G) (Fintype.card I) D m := by
    by_contra! hh
    obtain ⟨z,ha,hg⟩ := many hx hv hD m (p := fun t ↦ B < F t) hh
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

theorem rotate (z : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ (z*u).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨conj z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  rw [← mul_div_assoc,Complex.mul_conj, ← Complex.ofReal_div,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,sq,mul_div_cancel_right₀ _ hp.ne']

theorem contract (z : ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1) : (z*u).re ≤ ‖z‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

omit [Nonempty X] in
theorem norm_average (f : X → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  obtain ⟨u,hu,h⟩ := rotate (𝔼 x, f x)
  rw [← h, Finset.expect_mul,Complex.re_expect]
  exact Finset.expect_le_expect fun _ _ ↦ contract _ hu

theorem transfer {x : Seed} {v : Batch} (hx : Marginal x) (hv : Select x v)
    {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {F : X → ℂ} (hf : ∀ t, ‖F t‖ ≤ 1)
    {B : ℝ} (hb : 0 ≤ B)
    (hz : ∀ z : Fin m → Trial, Spaced v D z → ‖𝔼 j, F (z j).1‖ ≤ B) :
    ‖𝔼 t, F t‖ ≤ B + fee (Fintype.card G) (Fintype.card I) D m := by
  obtain ⟨u,hu,h⟩ := rotate (𝔼 t, F t)
  rw [← h, Finset.expect_mul,Complex.re_expect]
  refine scalar hx hv hD hm (fun t ↦ (contract _ hu).trans (hf t)) hb ?_
  intro z hd
  rw [← Complex.re_expect,← Finset.expect_mul]
  exact (contract _ hu).trans (hz _ hd)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhasePacking
