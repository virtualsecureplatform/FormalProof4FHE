import FormalProof4FHE.LWE.GSWOneCircularPackedSecurityGame

/-! # Iterated differences when each term changes with probability below one half -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightedChanges
open Filter
open RareShift (step diff Fixed chance touch)
open LocalChanges (Bound)

/-! ## Weighted sums of the absolute iterated differences -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J] [Nonempty J] (d : J → X)
  {q R B : ℝ} {S : Set J} {f : X → ℝ}

theorem charge (hs : chance S ≤ q) (hf : Fixed d S f) (x : X) :
    |diff d f x| + (1-2*q)*|f x| ≤ step d (fun y ↦ |f y|) x := by
  have ha : Fixed d S (fun y ↦ |f y|) := fun j h y ↦ congrArg abs (hf j h y)
  rw [RareShift.split d ha]
  linarith [RareShift.cost d hf x,mul_le_mul_of_nonneg_right hs (abs_nonneg (f x))]

omit [Nonempty J] in
/-- The sum of the first t+1 absolute differences, with weights 1,R,…,R^t. -/
noncomputable def weight (R : ℝ) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => fun x ↦ |f x|
  | n+1 => fun x ↦ |f x| + R * weight R (diff d f) n x

omit [Nonempty J] in
theorem last_le (hR : 0 ≤ R) (t : ℕ) (f : X → ℝ) (x : X) :
    R^t * |(diff d)^[t] f x| ≤ weight d R f t x := by
  induction t generalizing f with
  | zero => simp [weight]
  | succ t ih =>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,weight]
    exact (mul_le_mul_of_nonneg_left (ih _) hR).trans (le_add_of_nonneg_left (abs_nonneg _))

omit [Nonempty J] in
theorem mean (R : ℝ) (t : ℕ) (f : X → ℝ) (x : X) :
    step d (weight d R f (t+1)) x =
      step d (fun y ↦ |f y|) x + R * step d (weight d R (diff d f) t) x := by
  simp only [step,weight,Finset.expect_add_distrib,Finset.mul_expect]

theorem account (hs : chance S ≤ q) (hf : Fixed d S f) (hR : 0 ≤ R) (t : ℕ) (x : X) :
    (1+R*(1-2*q)) * weight d R f t x ≤ |f x| + R * step d (weight d R f t) x := by
  induction t generalizing f with
  | zero =>
    simp only [weight]
    have h := (le_add_of_nonneg_left (abs_nonneg _)).trans (charge d hs hf x)
    linarith [mul_le_mul_of_nonneg_left h hR]
  | succ t ih =>
    rw [mean,weight]
    have h := ih (RareShift.diff_fixed d hf)
    linarith [mul_le_mul_of_nonneg_left (add_le_add h (charge d hs hf x)) hR]

end

/-! ## One maximum bounds every order of the weighted sum -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J] [Nonempty J] (d : J → X)
  {q R B : ℝ} {S : Set J} {f : X → ℝ}

variable {I : Type} [Fintype I] {A : I → Set J} {g : I → X → ℝ}

/-- The number of terms can be arbitrary. The bound on magnitudes
is imposed at each common argument. -/
def Budget (q B : ℝ) (F : X → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (A : I → Set J) (g : I → X → ℝ),
    (∀ i, chance (A i) ≤ q ∧ Fixed d (A i) (g i)) ∧
    (∀ v, (∑ i, |g i v|) ≤ B) ∧ F = ∑ i, g i

theorem total (hg : ∀ i, chance (A i) ≤ q ∧ Fixed d (A i) (g i))
    (hb : ∀ x, (∑ i, |g i x|) ≤ B) (hR : 0 ≤ R) (t : ℕ) (x : X) :
    (1+R*(1-2*q)) * (∑ i, weight d R (g i) t) x ≤
      B + R * step d (∑ i, weight d R (g i) t) x := by
  rw [RareShift.step_sum,Finset.sum_apply,Finset.sum_apply,
    Finset.mul_sum,Finset.mul_sum]
  refine le_trans (b := (∑ i, |g i x|) + _) ?_ (add_le_add (hb x) le_rfl)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ account d (hg i).1 (hg i).2 hR t x

theorem maximum [Fintype X] (hR : 0 ≤ R) (hr : 2*q*R < 1)
    (h : ∀ x, (1+R*(1-2*q)) * f x ≤ B + R * step d f x) (x : X) :
    f x ≤ B/(1-2*q*R) := by
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ f ⟨x,Finset.mem_univ _⟩
  refine (hy x (Finset.mem_univ _)).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  have hs := RareShift.step_le d (fun z ↦ hy z (Finset.mem_univ _)) y
  linarith [h y,mul_le_mul_of_nonneg_left hs hR]

omit [Nonempty J] in
theorem linear (g : I → X → ℝ) (t : ℕ) :
    (diff d)^[t] (∑ i, g i) = ∑ i, (diff d)^[t] (g i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply',ih,RareShift.diff_sum]

theorem power [Fintype X] (hR : 0 < R) (hr : 2*q*R < 1) (h : Budget d q B f) (t : ℕ) :
    Bound d t (B/(1-2*q*R) * R⁻¹^t) f := by
  obtain ⟨I,hI,A,g,hg,hb,rfl⟩ := h
  intro x
  rw [linear,Finset.sum_apply,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have hu := maximum d hR.le hr (total d hg hb hR.le t) x
  rw [Finset.sum_apply] at hu
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ ↦ last_le d hR.le t (g i) x).trans hu

theorem estimate [Fintype X] (hR : 0 < R) (hr : 2*q*R < 1) (h : Budget d q B f)
    {ε δ : ℝ} {F : X → ℝ} (hf : ∀ x, |F x - f x| ≤ δ) (he : ∀ x, |step d F x| ≤ ε)
    (t : ℕ) (x : X) :
    |F x| ≤ (2^t-1)*ε + (2^t*δ + B/(1-2*q*R) * R⁻¹^t) :=
  LocalChanges.estimate d (LocalChanges.perturb d (power d hR hr h t) hf) he x

end

end FormalProof4FHE.LWE.GSWOneCircular.WeightedChanges
