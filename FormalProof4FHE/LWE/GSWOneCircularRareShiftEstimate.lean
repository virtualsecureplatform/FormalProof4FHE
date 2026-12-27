import FormalProof4FHE.LWE.GSWOneCircularRareShiftAverage

/-! # Iterated comparison for a sum of locally invariant terms -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.RareShift
open Filter

/-! ## A bound independent of the number of local summands -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

theorem iter_sum {I : Type} [Fintype I] (f : I → X → ℝ) (l : ℕ) :
    (step d)^[l] (∑ i, f i) = ∑ i, (step d)^[l] (f i) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply',ih,step_sum]
    simp only [Function.iterate_succ_apply']

def Budget (l : ℕ) (B : ℝ) (F : X → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Set J) (f : I → X → ℝ),
    (∀ i, (l:ℝ)*chance (S i) ≤ 1/2 ∧ Fixed d (S i) (f i)) ∧
    (∀ v, (∑ i, |f i v|) ≤ B) ∧ F = ∑ i, f i

theorem bound {l : ℕ} {B : ℝ} {F : X → ℝ} (hb : Budget d l B F) (v : X) :
    |F v| ≤ B := by
  obtain ⟨I,hI,S,f,_,he,rfl⟩ := hb
  rw [Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (he v)

variable [Nonempty J]

theorem iter_le {B : ℝ} {f : X → ℝ} (hf : ∀ v, f v ≤ B) (l : ℕ) :
    ∀ v, (step d)^[l] f v ≤ B := by
  induction l with
  | zero => exact hf
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact step_le d ih

theorem reduce {l : ℕ} (hl : 0 < l) {B : ℝ} {F : X → ℝ} (h : Budget d l B F) :
    Budget d l (2/l * B) (diff d F) := by
  obtain ⟨I,hI,S,f,hf,hb,rfl⟩ := h
  refine ⟨I,hI,S,fun i ↦ diff d (f i),
    fun i ↦ ⟨(hf i).1,diff_fixed d (hf i).2⟩,?_,diff_sum d f⟩
  intro v
  let g (i : I) (w : X) := |f i w|
  have he (w : X) : (∑ i, g i) w ≤ B := by rw [Finset.sum_apply]; exact hb w
  have hu := iter_le d he l v
  rw [iter_sum,Finset.sum_apply] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,Finset.mul_sum]
  have hh (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
      (l:ℝ)*|diff d (f i) v| ≤ 2*(step d)^[l] (g i) v :=
    count d (hf i).2 (hf i).1 v
  exact (Finset.sum_le_sum hh).trans (by rw [← Finset.mul_sum]; gcongr)

theorem repeated {l : ℕ} (hl : 0 < l) {B : ℝ} {F : X → ℝ} (h : Budget d l B F)
    (t : ℕ) : Budget d l ((2/l)^t * B) ((diff d)^[t] F) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact reduce d hl ih

end

/-! ## Transferring an average estimate to the unchanged point -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J] [Nonempty J]
  (d : J → X)

variable {b ε : ℝ} {F G : X → ℝ}

theorem powers (hb : ∀ v, |F v - G v| ≤ b) (t : ℕ) (v : X) :
    |(diff d)^[t] F v - (diff d)^[t] G v| ≤ 2^t*b := by
  induction t generalizing v with
  | zero => simpa using hb v
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact contract d ih v

theorem initial (he : ∀ v, |step d F v| ≤ ε) (t : ℕ) (v : X) :
    |F v - (diff d)^[t] F v| ≤ (2^t - 1)*ε := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    have h₁ : |F v - diff d F v| ≤ ε := by
      rw [diff,Pi.sub_apply,sub_sub_cancel]
      exact he v
    rw [Function.iterate_succ_apply']
    refine (abs_sub_le _ (diff d F v) _).trans
      ((add_le_add h₁ (contract d ih v)).trans_eq ?_)
    ring

theorem finite {l : ℕ} (hl : 0 < l) {B : ℝ} (hg : Budget d l B G)
    (hb : ∀ v, |F v - G v| ≤ b) (he : ∀ v, |step d F v| ≤ ε) (t : ℕ) (v : X) :
    |F v| ≤ (2^t - 1)*ε + 2^t * b + (2/l)^t * B := by
  let D := (diff d)^[t]
  have hi : |F v - D G v| ≤ (2^t - 1)*ε + 2^t * b :=
    (abs_sub_le _ (D F v) _).trans (add_le_add
      (initial d he t v) (powers d hb t v))
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (D G v))).trans
    (add_le_add hi (bound d (repeated d hl hg t) v))

end

end FormalProof4FHE.LWE.GSWOneCircular.RareShift
