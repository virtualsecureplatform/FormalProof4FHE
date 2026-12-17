import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedRates
import FormalProof4FHE.LWE.GSWOneCircularShuffleSparse

/-! # Square-grid cancellation for the probability of avoiding independent blocks -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid
open Extrapolate Polynomial

noncomputable def partialSum (p : ℝ) (n r : ℕ) :=
  ∑ j ∈ Finset.range r, (n.choose j : ℝ) * (-p)^j

theorem pascal (p : ℝ) (n r : ℕ) :
    partialSum p (n+1) (r+1) = partialSum p n (r+1) - p * partialSum p n r := by
  unfold partialSum
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun j ↦ (n.choose j : ℝ) * (-p)^j) r,
    Finset.mul_sum,add_sub_right_comm,← Finset.sum_sub_distrib]
  congr 1
  swap
  · simp
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
  ring

theorem error {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n r : ℕ) :
    |(1-p)^n - partialSum p n r| ≤ (n.choose r : ℝ) * p^r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [partialSum]
    | succ r => simp [partialSum,Finset.sum_range_succ']
  | succ n ih =>
    cases r with
    | zero =>
      simp only [partialSum,Finset.range_zero,Finset.sum_empty,sub_zero,Nat.choose_zero_right,
        Nat.cast_one,pow_zero,mul_one]
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1)
    | succ r =>
      rw [pascal,pow_succ,show (1-p)^n * (1-p) - (partialSum p n (r+1) -
        p * partialSum p n r) = ((1-p)^n - partialSum p n (r+1)) -
          p * ((1-p)^n - partialSum p n r) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hp.1]
      refine (add_le_add (ih (r+1)) (mul_le_mul_of_nonneg_left (ih r) hp.1)).trans_eq ?_
      rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

noncomputable def poly (p : ℝ) (r : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range r, descPochhammer ℝ j * C ((-p)^j / j.factorial)

theorem evaluate (p : ℝ) (r n : ℕ) :
    (poly p r).eval (n:ℝ) = partialSum p n r := by
  rw [poly,eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  have hn : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  field_simp

theorem degree (p : ℝ) {r : ℕ} (hr : 0 < r) : (poly p r).natDegree < r := by
  apply lt_of_le_of_lt (b := r-1) _ (by omega)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  refine natDegree_mul_le.trans ?_
  rw [descPochhammer_natDegree,natDegree_C]
  have := Finset.mem_range.mp hj
  omega

noncomputable def factor (r : ℕ) (p : ℝ) :=
  GridRecursion.average r (fun n ↦ (1-p)^n)

theorem suppression {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {u : ℕ} (hu : 0 < u)
    (hs : 12 * u * p ≤ 1) :
    |factor (2*u) p| ≤ ((2*(2*u)+1 : ℕ) : ℝ) * (1/2:ℝ)^(2*u) := by
  rw [factor,GridRecursion.average,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine Extrapolate.approximation 1 (2*u) _ _ (degree p (by omega)) _ ?_
  intro i hi
  rw [evaluate]
  refine (error hp _ _).trans ?_
  have hn : node 1 (2*u) i ≤ (2*u)^2 := by
    by_cases he : i = 2*u
    · simp [he,node_center]
    simpa using (node_range (d := 1) hi he).2
  have hc := Internal.Shuffle.scaled_choose _ u ((2*u:ℕ):ℝ) (by positivity)
    (show (node 1 (2*u) i : ℝ) ≤ ((2*u:ℕ):ℝ) * ((2*u:ℕ):ℝ) by
      rw [← sq]; exact_mod_cast hn)
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hp.1 _)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) hp.1)
  push_cast
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid
