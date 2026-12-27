import FormalProof4FHE.LWE.GSWOneCircularGoodChangesRestricted

/-! # The cost of excluded inputs under independent translations -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.GoodChanges
open Filter
open RareShift (step diff)
open LocalChanges (cut commute cut_const)

/-! ## Controlling every excluded input in a cube of changes -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

noncomputable def addMean (f : X → ℝ) := f + step d f

theorem distribute (t : ℕ) (f g : X → ℝ) (u x : X) :
    (addMean d)^[t] (fun y ↦ f y + g (y+u)) x =
      (addMean d)^[t] f x + (addMean d)^[t] g (x+u) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply',addMean,Pi.add_apply,step,ih,
      add_right_comm x _ u,Finset.expect_add_distrib]
    ring

theorem cap [Nonempty J] {f : X → ℝ} {M : ℝ} (h : ∀ x, step d f x ≤ M) (t : ℕ) (x : X) :
    (addMean d)^[t] f x ≤ f x + (2^t-1)*M := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have hh : step d ((addMean d)^[t] f) x ≤ M + (2^t-1)*M := by
      refine (Finset.expect_le_expect fun i _ ↦ ih (x+d i)).trans ?_
      rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
      exact add_le_add (h _) le_rfl
    rw [Function.iterate_succ_apply',addMean,Pi.add_apply]
    exact (add_le_add (ih x) hh).trans_eq (by ring)

def Covers (P : X → Prop) (g : X → ℝ) := ∀ x, 0 ≤ g x ∧ (¬P x → 1 ≤ g x)

omit [Fintype J] in
theorem more {P : X → Prop} {g : X → ℝ} (h : Covers P g) (i : J) :
    Covers (both d i P) (fun x ↦ g x + g (x+d i)) := by
  intro x
  obtain ⟨ha,hb⟩ := h x
  obtain ⟨hc,he⟩ := h (x+d i)
  refine ⟨add_nonneg ha hc,fun hn ↦ ?_⟩
  by_cases hx : P x
  · exact (he (fun hh ↦ hn ⟨hx,hh⟩)).trans (le_add_of_nonneg_left ha)
  exact (hb hx).trans (le_add_of_nonneg_right hc)

theorem penalty [Nonempty J] {B : ℝ} {P : X → Prop} {f g : X → ℝ}
    (hg : Covers P g) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) (t : ℕ) (x : X) :
    LocalChanges.mass d t f x ≤ keep d t P f x + (2^t*B) * (addMean d)^[t] g x := by
  induction t generalizing f g P B with
  | zero =>
    rw [LocalChanges.mass,keep,pow_zero,one_mul,Function.iterate_zero_apply]
    split
    · exact le_add_of_nonneg_right (mul_nonneg hp (hg x).1)
    · next hn =>
      rw [zero_add]
      exact (hb x).trans (le_mul_of_one_le_right hp ((hg x).2 hn))
  | succ t ih =>
    have h (i : J) (y : X) : |cut d i f y| ≤ 2*B := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
    have he := Finset.expect_le_expect (s := Finset.univ) (fun i _ ↦
      ih (more d hg i) (h i) (by positivity))
    simp only [distribute,Finset.expect_add_distrib,← Finset.mul_expect,
      Finset.expect_const Finset.univ_nonempty] at he
    rw [LocalChanges.mass,keep,Function.iterate_succ_apply',addMean,Pi.add_apply,step,
      pow_succ,mul_assoc _ 2 B]
    exact he

def Controlled (t : ℕ) (b : ℝ) (f g : X → ℝ) :=
  ∀ x, |(diff d)^[t] f x| ≤ b + 2^t * (addMean d)^[t] g x

variable {P : X → Prop} {f g : X → ℝ} {q b : ℝ} {t : ℕ}

theorem restricted [Nonempty J] (h : Local d P q f) (hq : 0 ≤ q)
    (hg : Covers P g) (hb : ∀ y, |f y| ≤ 1) (ht : (2*t*q)^t ≤ b) :
    Controlled d t b f g := by
  intro x
  have he := penalty d hg hb zero_le_one t x
  rw [mul_one] at he
  exact (LocalChanges.power d t f x).trans (he.trans (add_le_add
    ((decay d h hq hb t t le_rfl x).trans ht) le_rfl))

theorem estimate [Nonempty J] {ε M : ℝ} (h : Controlled d t b f g)
    (he : ∀ v, |step d f v| ≤ ε) (hg : ∀ v, step d g v ≤ M) (x : X) :
    |f x| ≤ (2^t-1)*ε + (b + 2^t*(g x + (2^t-1)*M)) :=
  (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ ((diff d)^[t] f x))).trans
    (add_le_add (RareShift.initial d he t x) ((h x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap d hg t x) (by positivity)))))

end

/-! ## Averaging the test and the exception probability together -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

variable {f g : X → ℝ} {t : ℕ} {b : ℝ}

theorem move (h : Controlled d t b f g) (u : X) :
    Controlled d t b (fun x ↦ f (u+x)) (fun x ↦ g (u+x)) := by
  have hd (n : ℕ) (v : X) :
      (diff d)^[n] (fun x ↦ f (u+x)) v = (diff d)^[n] f (u+v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply',diff,Pi.sub_apply,step,ih,← add_assoc]
  have ha (n : ℕ) (v : X) :
      (addMean d)^[n] (fun x ↦ g (u+x)) v = (addMean d)^[n] g (u+v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply',addMean,Pi.add_apply,step,ih,← add_assoc]
  intro x
  rw [hd,ha]
  exact h _

theorem reset [Nonempty J] (ht : 0 < t) (h : Controlled d t b f g) (c : ℝ) :
    Controlled d t b (fun x ↦ f x - c) g := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have eq : diff d (fun x ↦ f x - c) = diff d f := by
    funext x
    simp only [diff,step,Pi.sub_apply,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty,sub_sub_sub_cancel_right]
  simpa only [Controlled,Function.iterate_succ_apply,eq] using h

variable {I : Type} [Fintype I] {F G : I → X → ℝ} {B : I → ℝ}

theorem blend (h : ∀ i, Controlled d t (B i) (F i) (G i)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Controlled d t (∑ i, w i * B i) (fun x ↦ ∑ i, w i * F i x) (fun x ↦ ∑ i, w i * G i x) := by
  have hd (n : ℕ) (v : X) : (diff d)^[n] (fun x ↦ ∑ i, w i * F i x) v =
      ∑ i, w i * (diff d)^[n] (F i) v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [diff,Pi.sub_apply,step,ih,Finset.expect_sum_comm,← Finset.mul_expect,
        ← Finset.sum_sub_distrib,← mul_sub,Function.iterate_succ_apply']
  have ha (n : ℕ) (v : X) : (addMean d)^[n] (fun x ↦ ∑ i, w i * G i x) v =
      ∑ i, w i * (addMean d)^[n] (G i) v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [addMean,Pi.add_apply,step,ih,Finset.expect_sum_comm,← Finset.mul_expect,
        ← Finset.sum_add_distrib,← mul_add,Function.iterate_succ_apply']
  intro v
  rw [hd,ha,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg (hw i),mul_left_comm _ (w i),← mul_add]
  exact mul_le_mul_of_nonneg_left (h i v) (hw i)

theorem average (h : ∀ i, Controlled d t (B i) (F i) (G i)) :
    Controlled d t (𝔼 i, B i) (fun x ↦ 𝔼 i, F i x) (fun x ↦ 𝔼 i, G i x) := by
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  exact blend d h _ (by intro i; positivity)

theorem uniform [Nonempty I] (h : ∀ i, Controlled d t b (F i) (G i)) :
    Controlled d t b (fun x ↦ 𝔼 i, F i x) (fun x ↦ 𝔼 i, G i x) := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using average d (B := fun _ ↦ b) h

open OracleComp BoundedMoment

theorem fixed (μ : ProbComp I) (h : ∀ i, Controlled d t b (F i) (G i)) :
    Controlled d t b (fun x ↦ expectation μ (fun i ↦ F i x))
      (fun x ↦ expectation μ (fun i ↦ G i x)) := by
  rw [← expectation_const μ b]
  exact blend d (B := fun _ ↦ b) h (fun i ↦ Pr[= i | μ].toReal) (fun _ ↦ ENNReal.toReal_nonneg)

end

end FormalProof4FHE.LWE.GSWOneCircular.GoodChanges
