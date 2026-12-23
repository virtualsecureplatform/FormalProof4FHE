import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedSweepFamily

/-! # Pointwise control of the remaining column weights -/

open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep
open Extrapolate

private noncomputable def slope (q : ℝ) (j : ℕ) :=
  if j ≤ 1 then 1-q else (q^j-q)/(1-(j:ℝ))

private theorem lower {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    (j:ℝ) * q^j * (1-q) ≤ q - q^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : (j:ℝ) * q^(j+1) * (1-q) ≤ (j:ℝ) * q^j * (1-q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq.1 hq.2 (Nat.le_succ j)) (by positivity)) (sub_nonneg.mpr hq.2)
    rw [Nat.cast_succ,pow_succ q (j+1)]
    linarith

private theorem decreasing {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Antitone (slope q) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases hj : j ≤ 1
  · interval_cases j
    · simp [slope]
    norm_num [slope]
    nlinarith [sq_nonneg (1-q)]
  have hp : (1:ℝ) < j := by exact_mod_cast (lt_of_not_ge hj)
  simp only [slope,hj,show ¬j+1 ≤ 1 by omega,↓reduceIte,Nat.cast_succ]
  rw [← neg_div_neg_eq (q^(j+1)-q),← neg_div_neg_eq (q^j-q),
    div_le_div_iff₀ (by linarith) (by linarith)]
  have hh := lower hq j
  rw [pow_succ] at hh ⊢
  nlinarith

theorem one_bound (r : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    |Extra.grid r (fun j ↦ q^j)| ≤ 1-q := by
  have hn (j : ℕ) : 0 ≤ slope q j := by
    unfold slope
    split
    · exact sub_nonneg.mpr hq.2
    next h =>
      have hp : (1:ℝ) < j := by exact_mod_cast (lt_of_not_ge h)
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (by
        simpa using pow_le_pow_of_le_one hq.1 hq.2 (show 1 ≤ j by omega)))
        (by linarith)
  have he : Extrapolate.difference 4 r (fun j ↦ (q^j-q^1)/(1-(j:ℝ))) =
      Extrapolate.difference 4 r (slope q) := by
    refine Sides.line_congr r (f := fun i ↦ (q^(node 4 r i)-q^1)/(1-(node 4 r i:ℝ)))
      (g := fun i ↦ slope q (node 4 r i)) ?_
    intro i hi
    by_cases h : i = r
    · simp [h,node_center,slope]
    have hh := (node_range (d := 4) hi h).1
    simp [slope,show ¬ node 4 r i ≤ 1 by omega]
  rw [Extra.grid,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,he]
  simpa [slope] using decreasing_bound 4 r _ hn (decreasing hq)

private theorem scale_grid (r : ℕ) (a : ℝ) (F : ℕ → ℝ) :
    Extra.grid r (fun j ↦ a * F j) = a * Extra.grid r F := by
  simpa [Extra.sweep] using Extra.weighted (Finset.univ : Finset Unit) r 1
    (fun _ ↦ a) (fun _ ↦ F)

theorem power (r t : ℕ) (q : ℝ) :
    Extra.sweep r t (fun j ↦ q^j) = Extra.grid r (fun j ↦ q^j) ^ t := by
  induction t with
  | zero => simp [Extra.sweep]
  | succ t ih =>
    have he (i : ℕ) : Extra.sweep r t (fun j ↦ q^(i+j)) =
        Extra.grid r (fun j ↦ q^j)^t * q^i := by
      have hx := Extra.weighted (Finset.univ : Finset Unit) r t (fun _ ↦ q^i)
        (fun _ j ↦ q^j)
      simpa [pow_add,ih,mul_comm] using hx
    rw [Extra.sweep]
    simp_rw [he]
    rw [scale_grid,pow_succ]

theorem cap (u t : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |multiplier u t p| ≤ p^t := by
  rw [multiplier,power,abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa using one_bound (2*u) (q := 1-p) ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩

theorem interval_bound (c m u : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    multiplier u (rounds c m) p ∈ Set.Icc (0:ℝ) (p^rounds c m) := by
  refine ⟨?_,(le_abs_self _).trans (cap _ _ hp)⟩
  rw [multiplier,power,rounds,repeats,mul_assoc 2,mul_assoc 2,pow_mul]
  exact pow_nonneg (sq_nonneg _) _

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep
