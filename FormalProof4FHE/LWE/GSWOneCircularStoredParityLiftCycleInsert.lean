import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleMoment

/-! # Blockwise insertion of a prescribed sum with constant second-moment loss -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Moment
variable {B : Type} [Fintype B] [Nonempty B] {X : Type} [AddCommGroup X] (T : B → X)

omit [Nonempty B] in
theorem compose_heat (F : X → ℝ) (u v : ℕ) (x : X) :
    heat T F (u+v) x = heat T (heat T F u) v x := by
  induction v generalizing x with
  | zero => rfl
  | succ v ih =>
    rw [Nat.add_succ,heat]
    conv_rhs => rw [heat]
    exact Finset.expect_congr rfl fun i _ ↦ ih _

omit [Nonempty B] in
theorem heat_mono {F G : X → ℝ} {c : ℝ} (h : ∀ x, F x ≤ c * G x) (v : ℕ) (x : X) :
    heat T F v x ≤ c * heat T G v x := by
  induction v generalizing x with
  | zero => exact h x
  | succ v ih =>
    rw [heat,heat,Finset.mul_expect]
    exact Finset.expect_le_expect fun i _ ↦ ih _

def Reach (d : ℕ) (w : X) : Prop :=
  ∀ (t : ℕ) (F : X → ℝ) (x : X),
    (heat T F (d*t) (x+w))^2 ≤ (1 + (Fintype.card B:ℝ) / (t+1))^d *
      heat T (fun y ↦ (F y)^2) (d*(t+1)) x

omit [Nonempty B] in
theorem reach_zero : Reach T 0 0 := by
  intro t F x
  simp [heat]

theorem reach_step (b : B) : Reach T 1 (T b) := by
  intro t F x
  simpa only [one_mul,pow_one] using insert_step T F b t x

omit [Nonempty B] in
theorem reach_add {d e : ℕ} {w v : X} (h : Reach T d w) (g : Reach T e v) :
    Reach T (d+e) (w+v) := by
  intro t F x
  rw [add_mul,add_mul,compose_heat,← add_assoc]
  apply (g t (heat T F (d*t)) (x+w)).trans
  rw [pow_add,compose_heat,mul_comm (_ ^ d),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha (y) :
      (heat T F (d*t) (y+w))^2 ≤ (1 + (Fintype.card B:ℝ) / (t+1))^d *
        heat T (fun y ↦ (F y)^2) (d*(t+1)) y := h t F y
  have hb := heat_mono T ha (e*(t+1)) x
  suffices ∀ (m : ℕ) (y : X), heat T (fun z ↦ (heat T F (d*t) (z+w))^2) m y =
      heat T (fun z ↦ (heat T F (d*t) z)^2) m (y+w) by
    rw [this] at hb
    exact hb
  intro m y
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [heat,heat]
    exact Finset.expect_congr rfl fun i _ ↦ by rw [ih,add_right_comm]

omit [Nonempty B] in
theorem reach_sum {ι : Type} (S : Finset ι) (v : ι → X) (d : ℕ)
    (h : ∀ i ∈ S, Reach T d (v i)) : Reach T (S.card*d) (∑ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty => simpa using reach_zero T
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm (_ * d),Finset.sum_insert hi]
    exact reach_add T (h i (by simp)) (ih fun j hj ↦ h j (by simp [hj]))

theorem power_bound (d : ℕ) {a : ℝ} (ha : 0 ≤ a) (hd : 2*d*a ≤ 1) :
    (1+a)^d ≤ 1 + 2*d*a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ] at hd ⊢
    have he : 2*d*a ≤ 1 := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih he) (by positivity : (0:ℝ) ≤ 1+a)).trans
    linarith only [mul_le_mul_of_nonneg_right he ha]

omit [Nonempty B] in
theorem insert_many {d : ℕ} {w : X} (h : Reach T d w) (t : ℕ)
    (ht : 2*d*Fintype.card B ≤ t+1) (F : X → ℝ) (hf : ∀ y, (F y)^2 = F y) (x : X) :
    (heat T F (d*t) (x+w))^2 ≤ 2 * heat T F (d*(t+1)) x := by
  apply (h t F x).trans
  have hn : 0 ≤ heat T F (d*(t+1)) x := by
    suffices ∀ m z, 0 ≤ heat T F m z from this _ _
    intro m
    induction m with
    | zero => intro z; rw [heat,← hf z]; exact sq_nonneg _
    | succ m ih => intro z; rw [heat]; exact Finset.expect_nonneg fun _ _ ↦ ih _
  simp only [hf]
  apply mul_le_mul_of_nonneg_right _ hn
  have hd : 2*(d:ℝ)*((Fintype.card B:ℝ)/(t+1)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast ht
  exact (power_bound d (by positivity) hd).trans (by linarith)

end Moment

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
