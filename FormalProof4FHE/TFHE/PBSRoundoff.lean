module

public import FormalProof4FHE.TFHE.PBSStockhamBackend

@[expose] public section

/-!
# From scalar rounding to complex arithmetic

The interleaved complex multiply first rounds the products by the
imaginary part. Its two final lanes are fused multiply-add/subtract
operations. Addition uses a separate rounding. These lemmas account
for that order without assuming any cancellation between errors.

The scalar contract is relative and uses an unrestricted exponent
range. Applying it to hardware requires the relative bound on the
operations actually performed. Overflow and underflow are outside
that contract.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

def u : ℝ := 1/2^53

/-- Two successive rounds amplify the first error by at most 1+u. -/
def twoRounds : ℝ := u*(1+u) + u

/-- Multiplication by a table coefficient includes its 4u approximation. -/
def twistTol : ℝ := twoRounds*(1+4*u) + 4*u

/-- Accuracy proved for the concrete radix network with fused products.
The generic local contract continues to allow 2⁻⁴⁹. -/
def stageTol : ℝ := 33/2^55

theorem u_pos : 0 < u := by unfold u; positivity

/-- Operations shared by the ideal and finite-exponent models. -/
structure Engine where
  fl : ℝ → ℝ
  coeff : ℤ → ℂ

/-- Relative scalar error and accuracy of unscaled trigonometric coefficients. -/
structure Arithmetic extends Engine where
  rounded : ∀ x, |fl x - x| ≤ u * |x|
  table : ∀ k, ‖coeff k - turn k‖ ≤ 4*u

namespace Engine

variable (f : Engine)

def pair (z : ℂ) : ℂ := ⟨f.fl z.re, f.fl z.im⟩

/-- In the first lane this is `fma(x.re,y.re,-fl(x.im*y.im))`.
The swap and sign change used for multiplication by i are exact. -/
def cmul (x y : ℂ) : ℂ :=
  f.pair (x.re * y + Complex.I * f.pair (x.im * y))

end Engine

namespace Arithmetic

open Engine

variable (f : Arithmetic)

theorem pair_error (z : ℂ) : ‖f.pair z - z‖ ≤ u * ‖z‖ := by
  have hu := u_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have aux (a : ℝ) : (f.fl a - a) * (f.fl a - a) ≤ u^2 * (a*a) := by
    simpa only [mul_pow, sq_abs, ← pow_two] using
      pow_le_pow_left₀ (abs_nonneg _) (f.rounded a) 2
  rw [mul_add]
  exact add_le_add (aux _) (aux _)

theorem lanes (x y : ℂ) :
    f.cmul x y = ⟨f.fl (x.re*y.re - f.fl (x.im*y.im)),
      f.fl (x.re*y.im + f.fl (x.im*y.re))⟩ := by
  simp [cmul, pair, sub_eq_add_neg]

theorem cmul_tight (x y : ℂ) :
    ‖f.cmul x y - x*y‖ ≤ twoRounds * (‖x‖*‖y‖) := by
  have hu := u_pos
  let v : ℂ := x.re * y + Complex.I * f.pair (x.im * y)
  have he : v - x*y = Complex.I * (f.pair (x.im*y) - x.im*y) := by
    unfold v
    conv_lhs => rhs; lhs; rw [← Complex.re_add_im x]
    ring
  have ha : ‖v - x*y‖ ≤ u * (‖x‖*‖y‖) := by
    rw [he, norm_mul, Complex.norm_I, one_mul]
    refine (f.pair_error _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact Complex.abs_im_le_norm _
  have hv : ‖v‖ ≤ (1+u)*(‖x‖*‖y‖) := by
    refine (norm_le_norm_sub_add v (x*y)).trans ?_
    rw [norm_mul x]
    exact (add_le_add ha le_rfl).trans_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_
  refine (add_le_add ((f.pair_error v).trans (mul_le_mul_of_nonneg_left hv hu.le)) ha).trans ?_
  rw [← mul_assoc, ← add_mul]
  exact le_rfl

theorem cmul_error (x y : ℂ) :
    ‖f.cmul x y - x*y‖ ≤ (3*u) * (‖x‖*‖y‖) :=
  (f.cmul_tight _ _).trans (mul_le_mul_of_nonneg_right (by norm_num [twoRounds, u]) (by positivity))

theorem dot_error (v x y : ℂ) :
    ‖f.pair (v + f.cmul x y) - (v + x*y)‖ ≤ dotTol * (‖v‖ + ‖x‖*‖y‖) := by
  have hu := u_pos
  have he := f.cmul_error x y
  have hp : ‖f.cmul x y‖ ≤ (1+3*u) * (‖x‖*‖y‖) := by
    refine (norm_le_norm_sub_add _ (x*y)).trans ?_
    rw [norm_mul x]
    exact (add_le_add he le_rfl).trans_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (v + f.cmul x y) _).trans ?_
  rw [add_sub_add_left_eq_sub]
  have hv := (norm_add_le v (f.cmul x y)).trans (add_le_add le_rfl hp)
  refine (add_le_add ((f.pair_error _).trans (mul_le_mul_of_nonneg_left hv hu.le)) he).trans ?_
  rw [mul_add, add_assoc, ← mul_assoc, ← add_mul, mul_add dotTol]
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num [u,dotTol]) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by norm_num [u,dotTol]) (by positivity))

theorem factor_tight (x a b : ℂ) (h : ‖a-b‖ ≤ 4*u*‖b‖) :
    ‖f.cmul x a - x*b‖ ≤ twistTol * (‖x‖*‖b‖) := by
  have hu := u_pos
  have ha : ‖a‖ ≤ (1+4*u)*‖b‖ :=
    (norm_le_norm_sub_add a b).trans ((add_le_add h le_rfl).trans_eq (by ring))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x*a) _).trans ?_
  rw [← mul_sub, norm_mul]
  have hm := mul_le_mul_of_nonneg_left ha (norm_nonneg x)
  refine (add_le_add ((f.cmul_tight _ _).trans (mul_le_mul_of_nonneg_left hm (by unfold twoRounds; positivity)))
    (mul_le_mul_of_nonneg_left h (norm_nonneg x))).trans ?_
  calc
    _ = (twoRounds*(1+4*u) + 4*u)*(‖x‖*‖b‖) := by ring
    _ ≤ _ := le_rfl

theorem twist_tight (x : ℂ) (k : ℤ) :
    ‖f.cmul x (f.coeff k) - x*turn k‖ ≤ twistTol * ‖x‖ := by
  have h : ‖f.coeff k - turn k‖ ≤ 4*u*‖turn k‖ := by simpa [norm_turn] using f.table k
  simpa only [norm_turn,mul_one] using f.factor_tight x _ _ h

theorem factor_error (x a b : ℂ) (h : ‖a-b‖ ≤ 4*u*‖b‖) :
    ‖f.cmul x a - x*b‖ ≤ dotTol * (‖x‖*‖b‖) :=
  (f.factor_tight x a b h).trans
    (mul_le_mul_of_nonneg_right (by norm_num [twistTol,twoRounds,u,dotTol]) (by positivity))

theorem twist_error (x : ℂ) (k : ℤ) :
    ‖f.cmul x (f.coeff k) - x*turn k‖ ≤ dotTol * ‖x‖ := by
  have h : ‖f.coeff k - turn k‖ ≤ 4*u*‖turn k‖ := by simpa [norm_turn] using f.table k
  simpa only [norm_turn,mul_one] using f.factor_error x _ _ h

theorem scaled_error (x : ℂ) (k : ℤ) :
    ‖f.cmul x (f.coeff k/512) - (x*turn k)/512‖ ≤ dotTol * ‖x‖ / 512 := by
  have h : ‖f.coeff k/512 - turn k/512‖ ≤ 4*u*‖turn k/512‖ := by
    rw [← sub_div, norm_div, norm_div, norm_turn, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (f.table k) (norm_nonneg _)
  rw [mul_div_assoc x]
  refine (f.factor_error x _ _ h).trans_eq ?_
  rw [norm_div, norm_turn, Complex.norm_ofNat]
  ring

/-- Two rounded additions per summand in a radix-four butterfly. -/
theorem pair_tree_tight (a b x y : ℂ) {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hx : ‖x-a‖ ≤ u*A) (hy : ‖y-b‖ ≤ u*B) :
    ‖f.pair (x+y) - (a+b)‖ ≤ twoRounds*(A+B) := by
  have hu := u_pos
  have he : ‖x+y-(a+b)‖ ≤ u*(A+B) := by
    rw [add_sub_add_comm, mul_add]
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  have ht : ‖x+y‖ ≤ (1+u)*(A+B) := by
    refine (norm_le_norm_sub_add _ (a+b)).trans ?_
    exact (add_le_add he ((norm_add_le _ _).trans (add_le_add ha hb))).trans_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x+y) _).trans ?_
  refine (add_le_add ((f.pair_error _).trans (mul_le_mul_of_nonneg_left ht hu.le)) he).trans ?_
  rw [← mul_assoc, ← add_mul]
  exact le_rfl

theorem pair_tree (a b x y : ℂ) {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hx : ‖x-a‖ ≤ u*A) (hy : ‖y-b‖ ≤ u*B) :
    ‖f.pair (x+y) - (a+b)‖ ≤ 3*u*(A+B) :=
  (f.pair_tree_tight a b x y ha hb hx hy).trans
    (mul_le_mul_of_nonneg_right (by norm_num [twoRounds,u])
      (add_nonneg ((norm_nonneg _).trans ha) ((norm_nonneg _).trans hb)))

theorem butterfly_at {c δ : ℝ} (hc : twistTol*(1+c) + c ≤ δ)
    (a x : ℂ) (k : ℤ) {A : ℝ} (ha : ‖a‖ ≤ A) (hx : ‖x-a‖ ≤ c*A) :
    ‖f.cmul x (f.coeff k) - a*turn k‖ ≤ δ*A := by
  have hh : ‖x‖ ≤ (1+c)*A :=
    (norm_le_norm_sub_add _ a).trans ((add_le_add hx ha).trans_eq (by ring))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x*turn k) _).trans ?_
  rw [← sub_mul, norm_mul, norm_turn, mul_one]
  refine (add_le_add ((f.twist_tight _ _).trans (mul_le_mul_of_nonneg_left hh
    (by norm_num [twistTol,twoRounds,u]))) hx).trans ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right hc ((norm_nonneg _).trans ha)

theorem butterfly_error (a x : ℂ) (k : ℤ) {A : ℝ}
    (ha : ‖a‖ ≤ A) (hx : ‖x-a‖ ≤ 3*u*A) :
    ‖f.cmul x (f.coeff k) - a*turn k‖ ≤ butterflyTol*A :=
  f.butterfly_at (by norm_num [u,twistTol,twoRounds,butterflyTol]) a x k ha hx

theorem butterfly_tight (a x : ℂ) (k : ℤ) {A : ℝ}
    (ha : ‖a‖ ≤ A) (hx : ‖x-a‖ ≤ twoRounds*A) :
    ‖f.cmul x (f.coeff k) - a*turn k‖ ≤ stageTol*A :=
  f.butterfly_at (by norm_num [u,twistTol,twoRounds,stageTol]) a x k ha hx

end Arithmetic

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
