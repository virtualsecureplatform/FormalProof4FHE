import FormalProof4FHE.LWE.GSWOneCircularWalshMachineRatio

/-! # A uniform energy estimate for two permutation transitions -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshMachine

open Prediction
open Parity (combine)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal
open Filter
open LeftoverHash (binarySubsetSum)
open Finset

/-! ## Controlling a phase by differences along a short cycle -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "Perm" => Equiv.Perm S
local notation "States" => S → ℂ

theorem returns (σ : Perm) (hw : Fintype.card S ≤ w) (x : S) :
    ∃ j, 0 < j ∧ j ≤ w ∧ (σ^j) x = x := by
  obtain ⟨a,b,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (w+1) ↦ (σ^k.val) x) (by rw [Fintype.card_fin]; omega)
  have go (a b : Fin (w+1)) (h : a < b) (he : (σ^a.val) x = (σ^b.val) x) :
      ∃ j, 0 < j ∧ j ≤ w ∧ (σ^j) x = x := by
    refine ⟨b.val-a.val,by omega,by omega,?_⟩
    apply (σ^a.val).injective
    rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le h.le]
    exact he.symm
  exact (lt_or_gt_of_ne hn).elim (fun h ↦ go a b h he) (fun h ↦ go b a h he.symm)

omit [Fintype S] in
theorem along (σ : Perm) (x : S) (v : States) {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    ‖v x - z^j * v ((σ^j) x)‖ ≤
      ∑ t ∈ range j, ‖v ((σ^t) x) - z * v (σ ((σ^t) x))‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,pow_succ,pow_succ' σ,Equiv.Perm.mul_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z^j*v ((σ^j) x)) _).trans ?_
    refine add_le_add ih ?_
    rw [mul_assoc,← mul_sub,norm_mul,norm_pow,hz,one_pow,one_mul]

omit [Fintype S] in
theorem cycle (σ : Perm) (x : S) (v : States) {z : ℂ} (hz : ‖z‖ = 1)
    (hj : j ≤ w) (he : (σ^j) x = x) :
    ‖1-z^j‖^2 * ‖v x‖^2 ≤
      w * ∑ t ∈ range w, ‖v ((σ^t) x) - z * v (σ ((σ^t) x))‖^2 := by
  let g (t : ℕ) := ‖v ((σ^t) x) - z * v (σ ((σ^t) x))‖
  have hh := along σ x v hz j
  rw [he,show v x-z^j*v x = (1-z^j)*v x by ring,norm_mul] at hh
  have hu : ‖1-z^j‖ * ‖v x‖ ≤ ∑ t ∈ range w, g t :=
    hh.trans (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ ↦ norm_nonneg _))
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
  simpa [g] using sum_mul_sq_le_sq_mul_sq (range w) (fun _ ↦ 1) g

end

/-! ## Summing the cycle bounds over all states -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "Perm" => Equiv.Perm S
local notation "States" => S → ℂ

noncomputable def energy (v : States) := ∑ x, ‖v x‖^2
noncomputable def diff (σ : Perm) (z : ℂ) (v : States) := ∑ x, ‖v x - z*v (σ x)‖^2

theorem point (σ : Perm) (v : States) (hw : Fintype.card S ≤ w)
    {z : ℂ} (hz : ‖z‖ = 1) (x : S) :
    ((4*w:ℝ)^2 - 2*weight w z) * ‖v x‖^2 ≤
      2*(4*w:ℝ)^4 * (w * ∑ t ∈ range w, ‖v ((σ^t) x) - z*v (σ ((σ^t) x))‖^2) := by
  obtain ⟨j,hp,hj,he⟩ := returns σ hw x
  refine (mul_le_mul_of_nonneg_right (weight_bound hz hp hj) (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cycle σ x v hz hj he) (by positivity)

theorem energy_bound (σ : Perm) (v : States) (hw : Fintype.card S ≤ w)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ((4*w:ℝ)^2 - 2*weight w z) * energy v ≤ 2*(4*w:ℝ)^4*w^2 * diff σ z v := by
  rw [energy,Finset.mul_sum]
  refine (sum_le_sum fun x _ ↦ point σ v hw hz x).trans_eq ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  have he (t : ℕ) :
      ∑ x, ‖v ((σ^t) x) - z*v (σ ((σ^t) x))‖^2 = diff σ z v :=
    Equiv.sum_comp (σ^t) (fun x ↦ ‖v x - z*v (σ x)‖^2)
  simp only [he,sum_const,card_range,nsmul_eq_mul]
  ring

end

/-! ## One transition contracts squared norm on average -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "Perm" => Equiv.Perm S
local notation "States" => S → ℂ

noncomputable def step (p q : Perm) (z : ℂ) (v : States) : States :=
  fun x ↦ (v (p x) + z * v (q x)) / 2

theorem identity (p q : Perm) (v : States) {z : ℂ} (hz : ‖z‖ = 1) :
    4 * energy (step p q z v) + diff (p.symm.trans q) z v = 4 * energy v := by
  let g := fun x ↦ ‖v x - z * v ((p.symm.trans q) x)‖^2
  have he (x : S) :
      4 * ‖step p q z v x‖^2 + g (p x) = 2*(‖v (p x)‖^2 + ‖v (q x)‖^2) := by
    have hi := parallelogram_law_with_norm ℂ (v (p x)) (z*v (q x))
    rw [norm_mul,hz,one_mul] at hi
    simp only [g,step,Equiv.trans_apply,Equiv.symm_apply_apply,norm_div]
    norm_num
    linarith only [hi]
  unfold energy
  change 4 * _ + ∑ x, g x = _
  rw [← Equiv.sum_comp p g,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [he,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Equiv.sum_comp p (fun x ↦ ‖v x‖^2),Equiv.sum_comp q (fun x ↦ ‖v x‖^2)]
  ring

theorem contraction (p q : Perm) (v : States) (hw : Fintype.card S ≤ w) (hp : 0 < w)
    {z : ℂ} (hz : ‖z‖ = 1) :
    energy (step p q z v) ≤ ratio w z * energy v := by
  have h := energy_bound (p.symm.trans q) v hw hz
  have he := identity p q v hz
  rw [ratio,sub_mul,one_mul,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ (by positivity)]
  rw [show energy v - energy (step p q z v) = diff (p.symm.trans q) z v / 4 by
    linarith only [he]]
  linarith only [h]

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshMachine
