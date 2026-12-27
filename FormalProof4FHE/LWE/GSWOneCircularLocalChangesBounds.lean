import FormalProof4FHE.LWE.GSWOneCircularLocalChangesDifferences

/-! # Averaging bounds from fractional certificates at each point -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalChanges
open Filter
open RareShift (step diff)

/-! ## A new certificate may be chosen at each input -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

/-- Each point has its own weights. Changing the value from that at x
requires translations of total weight at least one. -/
def Local (q : ℝ) (f : X → ℝ) :=
  ∀ x, ∃ w p, p x = 0 ∧ Pays d w p (fun y ↦ f y - f x) ∧ (𝔼 j, w j) ≤ q

variable {f : X → ℝ} {B q : ℝ}

theorem paid (h : Local d q f) (t : ℕ) (x : X) (hb : ∀ y, mass d t f y ≤ B) (hp : 0 ≤ B) :
    mass d (t+1) f x ≤ (t+1:ℝ)*q*(2*B) := by
  obtain ⟨w,p,he,hw,hs⟩ := h x
  have hc := charge d hw x t
  rw [he,zero_mul,zero_add] at hc
  have eq : mass d (t+1) (fun y ↦ f y - f x) x = mass d (t+1) f x := by
    rw [mass,mass]
    simp only [cut_const]
  simp only [eq,cut_const] at hc
  refine hc.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2*B))
  rw [Finset.expect_mul]
  refine Finset.expect_le_expect fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.1 i)
  rw [two_mul]
  exact (cut_le d i t f x).trans (add_le_add (hb _) (hb _))

theorem decay (h : Local d q f) (hq : 0 ≤ q) (hb : ∀ y, |f y| ≤ B) (hp : 0 ≤ B)
    (T t : ℕ) (ht : t ≤ T) (x : X) : mass d t f x ≤ (2*T*q)^t * B := by
  induction t generalizing x with
  | zero => simpa only [pow_zero,one_mul,mass] using hb x
  | succ t ih =>
    refine (paid d h t x (ih (by omega)) (by positivity)).trans ?_
    rw [pow_succ']
    calc
      _ ≤ (T:ℝ)*q*(2*((2*T*q)^t*B)) := by
        have h' : (t:ℝ)+1 ≤ T := by exact_mod_cast ht
        gcongr
      _ = _ := by ring

theorem bound [Nonempty J] (h : Local d q f) (hq : 0 ≤ q) (hb : ∀ y, |f y| ≤ B)
    (t : ℕ) (x : X) :
    |(diff d)^[t] f x| ≤ (2*t*q)^t * B :=
  (power d t f x).trans (decay d h hq hb ((abs_nonneg _).trans (hb x)) t t le_rfl x)

end

/-! ## Bounds on powers of the averaging difference -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

def Bound (t : ℕ) (b : ℝ) (f : X → ℝ) := ∀ x, |(diff d)^[t] f x| ≤ b

variable {f g : X → ℝ} {t : ℕ} {b e : ℝ}

theorem move (h : Bound d t b f) (u : X) : Bound d t b (fun x ↦ f (u+x)) := by
  have eq (n : ℕ) (v : X) :
      (diff d)^[n] (fun x ↦ f (u+x)) v = (diff d)^[n] f (u+v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply',diff,Pi.sub_apply,step,ih,← add_assoc]
  exact fun x ↦ (congrArg abs (eq t x)).trans_le (h _)

theorem reset [Nonempty J] (ht : 0 < t) (h : Bound d t b f) (c : ℝ) :
    Bound d t b (fun x ↦ f x - c) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have eq : diff d (fun x ↦ f x - c) = diff d f := by
    funext x
    simp only [diff,step,Pi.sub_apply,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty,sub_sub_sub_cancel_right]
  simpa only [Bound,Function.iterate_succ_apply,eq] using h

theorem perturb [Nonempty J] (h : Bound d t b g) (hf : ∀ v, |f v - g v| ≤ e) :
    Bound d t (2^t*e+b) f := by
  intro x
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ ((diff d)^[t] g x))).trans
    (add_le_add (RareShift.powers d hf t x) (h x))

theorem estimate [Nonempty J] (h : Bound d t b f) (he : ∀ v, |step d f v| ≤ e) (x : X) :
    |f x| ≤ (2^t-1)*e+b :=
  (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ ((diff d)^[t] f x))).trans
    (add_le_add (RareShift.initial d he t x) (h x))

variable {I : Type} [Fintype I] {F : I → X → ℝ} {B : I → ℝ}

theorem blend (h : ∀ i, Bound d t (B i) (F i)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Bound d t (∑ i, w i * B i) (fun x ↦ ∑ i, w i * F i x) := by
  have eq (n : ℕ) (v : X) : (diff d)^[n] (fun x ↦ ∑ i, w i * F i x) v =
      ∑ i, w i * (diff d)^[n] (F i) v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [diff,Pi.sub_apply,step,ih,Finset.expect_sum_comm,← Finset.mul_expect,
        ← Finset.sum_sub_distrib,← mul_sub,Function.iterate_succ_apply']
  intro v
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (h i v) (hw i)

theorem average (h : ∀ i, Bound d t (B i) (F i)) :
    Bound d t (𝔼 i, B i) (fun x ↦ 𝔼 i, F i x) := by
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  exact blend d h _ (by intro i; positivity)

theorem uniform [Nonempty I] (h : ∀ i, Bound d t b (F i)) :
    Bound d t b (fun x ↦ 𝔼 i, F i x) := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using average d (B := fun _ ↦ b) h

open OracleComp BoundedMoment

theorem weighted (μ : ProbComp I) (h : ∀ i, Bound d t (B i) (F i)) :
    Bound d t (expectation μ B) (fun x ↦ expectation μ (fun i ↦ F i x)) :=
  blend d h (fun i ↦ Pr[= i | μ].toReal) (fun _ ↦ ENNReal.toReal_nonneg)

theorem fixed (μ : ProbComp I) (h : ∀ i, Bound d t b (F i)) :
    Bound d t b (fun x ↦ expectation μ (fun i ↦ F i x)) := by
  rw [← expectation_const μ b]
  exact weighted d μ (B := fun _ ↦ b) h

theorem mono (h : Bound d t b f) (he : b ≤ e) : Bound d t e f := fun x ↦ (h x).trans he

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalChanges
