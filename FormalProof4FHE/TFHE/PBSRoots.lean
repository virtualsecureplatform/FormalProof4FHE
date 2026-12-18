module

public import FormalProof4FHE.TFHE.PBSFiniteFFT

@[expose] public section

/-!
# A certified primitive root for the trigonometric table checker

Store the real and imaginary coordinates as integers in units of 2^(-107).
Starting from i, certify nine successive halvings of the angle. Each
check uses the residual after squaring and a lower bound on the real part
to distinguish the two square roots. No trigonometric library is trusted.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham.Roots

def productOK (a b c : Point) (limit : ℤ) : Bool :=
  decide (|ax a b - c.re*scale| + |ay a b - c.im*scale| ≤ limit*scale)

def angle (i : ℕ) : ℤ := 2^(9-i)

theorem halvings : ∀ i : Fin 9,
    productOK (half (i.val+1)) (half (i.val+1)) (half i.val) 4 = true ∧
    scale ≤ 2*(half (i.val+1)).re ∧ angle i.val = 2*angle (i.val+1) ∧
    0 ≤ angle (i.val+1) ∧ angle (i.val+1) ≤ 512 := by decide +kernel

noncomputable section

def Point.val (a : Point) : ℂ := ⟨a.re / (scale:ℝ), a.im / (scale:ℝ)⟩

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem product_error {a b c : Point} {n : ℤ} (h : productOK a b c n = true) :
    ‖a.val * b.val - c.val‖ ≤ n / (scale:ℝ) := by
  unfold productOK at h
  have hh := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true h)
  push_cast at hh
  have hs := scale_pos
  have hre : (a.val*b.val - c.val).re =
      ((ax a b:ℝ) - c.re*scale) / (scale:ℝ)^2 := by
    simp only [Point.val, Complex.sub_re, Complex.mul_re, ax]
    push_cast
    field_simp
  have him : (a.val*b.val - c.val).im =
      ((ay a b:ℝ) - c.im*scale) / (scale:ℝ)^2 := by
    simp only [Point.val, Complex.sub_im, Complex.mul_im, ay]
    push_cast
    field_simp
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hre,him,abs_div,abs_div,abs_of_pos (sq_pos_of_pos hs),← add_div]
  exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq (by field_simp)

theorem turn_nonneg {k : ℤ} (lo : 0 ≤ k) (hi : k ≤ 512) : 0 ≤ (turn k).re := by
  have he : (k:ℂ) * (Real.pi * Complex.I / 1024) =
      (((k:ℝ) * Real.pi / 1024 : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [turn,he,Complex.exp_ofReal_mul_I_re]
  apply Real.cos_nonneg_of_mem_Icc
  have hl : 0 ≤ (k:ℝ) := by exact_mod_cast lo
  have hh : (k:ℝ) ≤ 512 := by exact_mod_cast hi
  constructor <;> nlinarith [Real.pi_pos]

theorem halve {k : ℤ} {p q : Point} {e : ℝ} (lo : 0 ≤ k) (hi : k ≤ 512)
    (hx : scale ≤ 2*p.re) (h : productOK p p q 4 = true)
    (he : ‖q.val - turn (2*k)‖ ≤ e) :
    ‖p.val - turn k‖ ≤ 2*(4/(scale:ℝ) + e) := by
  have hr : (1:ℝ)/2 ≤ p.val.re := by
    change 1/2 ≤ (p.re:ℝ)/scale
    rw [le_div_iff₀ scale_pos]
    have h' : (scale:ℝ) ≤ 2*p.re := by exact_mod_cast hx
    linarith
  have hd : 1/2 ≤ ‖p.val + turn k‖ := by
    refine (le_trans ?_ (le_abs_self _)).trans (Complex.abs_re_le_norm _)
    rw [Complex.add_re]
    exact hr.trans (le_add_of_nonneg_right (turn_nonneg lo hi))
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ q.val _).trans
    (add_le_add (product_error h) he)
  rw [two_mul k, turn_add, ← pow_two, ← pow_two, sq_sub_sq, norm_mul] at hh
  norm_num only [Int.cast_ofNat] at hh
  nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (p.val-turn k))]

theorem half_error (i : ℕ) (hi : i ≤ 9) :
    ‖(half i).val - turn (angle i)‖ ≤ (2^i-1) * (8 / (scale:ℝ)) := by
  induction i with
  | zero =>
    have h : (half 0).val = Complex.I := by
      apply Complex.ext <;> norm_num [Point.val,half,scale]
    rw [h, show angle 0 = 512 by decide,turn_quarter]
    simp
  | succ i ih =>
    obtain ⟨a,b,c,r,s⟩ := halvings ⟨i,hi⟩
    have h := ih (by omega)
    change angle i = 2*angle (i+1) at c
    rw [c] at h
    refine (halve r s b a h).trans_eq ?_
    rw [pow_succ]
    ring

theorem seed_error : ‖seed.val - turn 1‖ ≤ 1/2^90 := by
  have h := half_error 9 le_rfl
  rw [show angle 9 = 1 by decide] at h
  exact h.trans (by norm_num [scale])

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham.Roots
