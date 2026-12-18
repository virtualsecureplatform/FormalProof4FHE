module

public import FormalProof4FHE.TFHE.PBSRoots

@[expose] public section

/-!
# Checking an exported SPQLIOS-Intl coefficient table

The checker constructs successive powers of the certified turn using
integer arithmetic, allowing for division error at every step. It checks
both the 2^(-51) complex error contract and the fractional-bit budget of
the finite-exponent proof. Array order follows the 2048th roots of unity.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham.Roots

theorem step_ok (a : Point) : productOK a seed (step a) 2 = true := by
  have h (z : ℤ) : |z - z / scale * scale| ≤ scale := by
    rw [mul_comm, ← eq_sub_of_add_eq (Int.emod_add_mul_ediv z scale),
      abs_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact (Int.emod_lt_of_pos _ (by decide)).le
  unfold productOK step
  simp only [decide_eq_true_eq, two_mul]
  exact add_le_add (h _) (h _)

noncomputable section

variable {k : ℕ} {a p : Point}

def Close (a : Point) (k : ℕ) := ‖a.val - turn k‖ ≤ k / (2:ℝ)^85

theorem close_one : Close one 0 := by
  have h : one.val = 1 := by apply Complex.ext <;> norm_num [Point.val,one,scale]
  simp [Close, h, turn_zero]

theorem Close.next (h : Close a k) (hk : k < 2048) : Close (step a) (k+1) := by
  unfold Close at *
  have hn : (k:ℝ) < 2048 := by exact_mod_cast hk
  have hs : ‖a.val‖ ≤ 2 := by
    refine (norm_le_norm_sub_add a.val (turn k)).trans ?_
    rw [norm_turn]
    linarith
  rw [Nat.cast_add, Nat.cast_one, turn_add]
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (step a).val (a.val*seed.val) (turn k*turn 1)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (a.val*seed.val) (a.val*turn 1) (turn k*turn 1)
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, norm_turn, mul_one] at h₂
  have h₃ := product_error (step_ok a)
  rw [norm_sub_rev] at h₃
  have h₄ := mul_le_mul hs seed_error (norm_nonneg _) (by norm_num)
  norm_num [scale] at h₃
  push_cast
  linarith

theorem entry_error (ok : entryOK k a p = true) (h : Close a k) (hk : k < 2048) :
    ‖p.val - turn k‖ ≤ 4*u := by
  simp only [entryOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have he : |(p.re:ℝ) - a.re| + |(p.im:ℝ) - a.im| ≤ 7*2^53 := by
    have h' := (Nat.cast_le (α := ℝ)).mpr ok.2
    push_cast at h'
    norm_num
    simpa using h'
  have hh : ‖p.val-a.val‖ ≤ 7*2^53 / (scale:ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Point.val, Complex.sub_re, Complex.sub_im, ← sub_div, abs_div,
      abs_of_pos scale_pos, ← add_div]
    exact div_le_div_of_nonneg_right he scale_pos.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ a.val _).trans ?_
  have hn : (k:ℝ) < 2048 := by exact_mod_cast hk
  unfold Close at h
  norm_num [scale] at hh
  unfold u
  linarith

theorem entry_grid {n : ℤ} (h : gridOK k n = true) :
    Grid (trigBits k) (n / (scale:ℝ)) := by
  simp only [gridOK,decide_eq_true_eq,← Int.dvd_iff_emod_eq_zero] at h
  obtain ⟨l,hl⟩ := h
  refine ⟨l, ?_⟩
  have hq : trigBits k ≤ 107 := by unfold trigBits; split <;> decide
  rw [hl]
  push_cast
  unfold scale
  push_cast
  field_simp
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hq, mul_comm]
  norm_num

structure Good (k : ℕ) (p : Point) : Prop where
  accuracy : ‖p.val - turn k‖ ≤ 4*u
  real_grid : Grid (trigBits k) p.val.re
  imag_grid : Grid (trigBits k) p.val.im

theorem scan_sound (h : Close a k) (xs : List Point)
    (hn : k + xs.length ≤ 2048) (ok : scan k a xs = true) (i : ℕ) (hi : i < xs.length) :
    Good (k+i) xs[i] := by
  induction xs generalizing a k i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.length_cons] at hn hi
    rw [scan, Bool.and_eq_true] at ok
    cases i with
    | zero =>
      have hg := ok.1
      simp only [entryOK,Bool.and_eq_true] at hg
      exact ⟨entry_error ok.1 h (by omega),entry_grid hg.1.1,entry_grid hg.1.2⟩
    | succ i =>
      rw [show k + (i+1) = (k+1) + i by omega, List.getElem_cons_succ]
      exact ih (h.next (by omega)) (by omega) ok.2 i (by omega)

def indexOf (z : ℤ) : ℕ := (z % 2048).toNat

theorem indexOf_lt (z : ℤ) : indexOf z < 2048 := by unfold indexOf; omega

theorem turn_mod (z : ℤ) : turn (indexOf z) = turn z := by
  rw [indexOf, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  conv_rhs => rw [← Int.emod_add_mul_ediv z 2048,turn_add,turn_full,mul_one]

theorem bits_mod (z : ℤ) : trigBits (indexOf z) = trigBits z := by
  unfold trigBits indexOf
  rw [show (((z%2048).toNat:ℤ) % 1024) = z%1024 by omega]

theorem table_good {xs : List Point} (ok : checkTable xs = true) (z : ℤ) :
    Good (indexOf z) (xs.getD (indexOf z) one) := by
  simp only [checkTable,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hi : indexOf z < xs.length := ok.1.symm ▸ indexOf_lt z
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simpa only [zero_add] using scan_sound close_one xs (by omega) ok.2 _ hi

/-- A successful replay supplies all trigonometric hypotheses of the
finite-exponent implementation at every integer angle. -/
def verified (xs : List Point) (ok : checkTable xs = true) : Twiddles where
  value z := (xs.getD (indexOf z) one).val
  accuracy z := by simpa only [turn_mod] using (table_good ok z).accuracy
  real_grid z := by simpa only [bits_mod] using (table_good ok z).real_grid
  imag_grid z := by simpa only [bits_mod] using (table_good ok z).imag_grid

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham.Roots
