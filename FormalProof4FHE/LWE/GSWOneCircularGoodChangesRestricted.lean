import FormalProof4FHE.LWE.GSWOneCircularIntervalCertificatesSecurity

/-! # Mixed differences with local certificates on a restricted set -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.GoodChanges
open Filter
open RareShift (step diff)
open LocalChanges (cut commute cut_const)

/-! ## Mixed differences using only cubes of good inputs -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

def both (j : J) (P : X → Prop) (x : X) := P x ∧ P (x + d j)

omit [Fintype J] in
theorem swap (i j : J) (P : X → Prop) :
    both d i (both d j P) = both d j (both d i P) := by
  funext x
  apply propext
  simp only [both,add_right_comm x (d i) (d j)]
  tauto

noncomputable def keep : ℕ → (X → Prop) → (X → ℝ) → X → ℝ
  | 0, P, f, x => if P x then |f x| else 0
  | t+1, P, f, x => 𝔼 j, keep t (both d j P) (cut d j f) x

theorem nonneg (t : ℕ) (P : X → Prop) (f : X → ℝ) (x : X) : 0 ≤ keep d t P f x := by
  induction t generalizing P f with
  | zero => rw [keep]; split <;> positivity
  | succ t ih => exact Finset.expect_nonneg fun _ _ ↦ ih _ _

theorem outside {P : X → Prop} {x : X} (hx : ¬P x) (t : ℕ) (f : X → ℝ) :
    keep d t P f x = 0 := by
  induction t generalizing P f with
  | zero => rw [keep,ite_eq_right hx]
  | succ t ih =>
    have he (j : J) : keep d t (both d j P) (cut d j f) x = 0 := ih (fun h ↦ hx h.1) _
    simp [keep,he]

theorem cut_le (j : J) (t : ℕ) (P : X → Prop) (f : X → ℝ) (x : X) :
    keep d t (both d j P) (cut d j f) x ≤ keep d t P f x + keep d t P f (x+d j) := by
  induction t generalizing f P with
  | zero =>
    rw [keep]
    split
    · next h =>
      rw [keep,keep,ite_eq_left h.1,ite_eq_left h.2]
      exact abs_sub _ _
    exact add_nonneg (nonneg d _ _ _ _) (nonneg d _ _ _ _)
  | succ t ih =>
    simp only [keep,← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun i _ ↦ ?_
    rw [commute,swap]
    exact ih _ _

theorem alternate (w : J → ℝ) (t : ℕ) (P : X → Prop) (f : X → ℝ) (x : X) :
    (𝔼 i, 𝔼 j, w j * keep d t (both d j (both d i P)) (cut d j (cut d i f)) x) =
      𝔼 j, w j * keep d (t+1) (both d j P) (cut d j f) x := by
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  rw [keep,Finset.mul_expect]
  exact Finset.expect_congr rfl fun i _ ↦ by rw [commute,swap]

def Pays (P : X → Prop) (w : J → ℝ) (p f : X → ℝ) :=
  (∀ j, 0 ≤ w j) ∧ (∀ y j, p (y + d j) ≤ p y + w j) ∧
    ∀ y, P y → f y ≠ 0 → 1 ≤ p y

variable {P : X → Prop} {f p : X → ℝ} {w : J → ℝ}

omit [Fintype J] in
theorem cut_pays (h : Pays d P w p f) (i : J) :
    Pays d (both d i P) w (fun y ↦ p y + w i) (cut d i f) := by
  refine ⟨h.1,?_,?_⟩
  · intro y j
    rw [add_right_comm (p y)]
    exact add_le_add (h.2.1 y j) le_rfl
  intro y hv hy
  by_cases hh : f y = 0
  · have he : f (y+d i) ≠ 0 := fun e ↦ hy (by simp [cut,hh,e])
    exact (h.2.2 _ hv.2 he).trans (h.2.1 y i)
  exact (h.2.2 _ hv.1 hh).trans (le_add_of_nonneg_right (h.1 i))

theorem charge (h : Pays d P w p f) (x : X) (t : ℕ) :
    keep d (t+1) P f x ≤ p x * keep d (t+1) P f x +
      (t+1:ℝ) * 𝔼 j, w j * keep d t (both d j P) (cut d j f) x := by
  induction t generalizing P f p with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,keep,Finset.mul_expect,← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun i _ ↦ ?_
    rw [← add_mul]
    split
    · next hp =>
      by_cases hi : cut d i f x = 0
      · simp [hi]
      exact le_mul_of_one_le_left (abs_nonneg _) ((cut_pays d h i).2.2 x hp hi)
    rw [mul_zero]
  | succ t ih =>
    have ha := Finset.expect_le_expect (s := Finset.univ)
      (fun i _ ↦ ih (cut_pays d h i))
    simp only [add_mul,Finset.expect_add_distrib,← Finset.mul_expect,alternate] at ha
    refine ha.trans_eq ?_
    rw [Nat.cast_succ,add_mul (_+1 : ℝ),one_mul]
    conv_rhs => lhs; rhs; rw [keep]
    ring

end

/-! ## Controlling the contribution of cubes inside the chosen set -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

def Local (P : X → Prop) (q : ℝ) (f : X → ℝ) :=
  ∀ x, P x → ∃ w p, p x = 0 ∧ Pays d P w p (fun y ↦ f y - f x) ∧ (𝔼 j, w j) ≤ q

variable {P : X → Prop} {f : X → ℝ} {B q : ℝ}

theorem paid (h : Local d P q f) (hq : 0 ≤ q) (t : ℕ) (x : X)
    (hb : ∀ y, keep d t P f y ≤ B) (hp : 0 ≤ B) :
    keep d (t+1) P f x ≤ (t+1:ℝ)*q*(2*B) := by
  by_cases hx : P x
  · obtain ⟨w,p,he,hw,hs⟩ := h x hx
    have hc := charge d hw x t
    rw [he,zero_mul,zero_add] at hc
    have eq : keep d (t+1) P (fun y ↦ f y - f x) x = keep d (t+1) P f x := by
      rw [keep,keep]
      simp only [cut_const]
    simp only [eq,cut_const] at hc
    refine hc.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2*B))
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.1 i)
    rw [two_mul]
    exact (cut_le d i t P f x).trans (add_le_add (hb _) (hb _))
  rw [outside d hx]
  positivity

theorem decay (h : Local d P q f) (hq : 0 ≤ q) (hb : ∀ y, |f y| ≤ 1)
    (T t : ℕ) (ht : t ≤ T) (x : X) : keep d t P f x ≤ (2*T*q)^t := by
  induction t generalizing x with
  | zero => rw [pow_zero,keep]; split <;> [exact hb _;norm_num]
  | succ t ih =>
    refine (paid d h hq t x (ih (by omega)) (by positivity)).trans ?_
    rw [pow_succ']
    calc
      _ ≤ (T:ℝ)*q*(2*(2*T*q)^t) := by
        have h' : (t:ℝ)+1 ≤ T := by exact_mod_cast ht
        gcongr
      _ = _ := by ring

end

end FormalProof4FHE.LWE.GSWOneCircular.GoodChanges
