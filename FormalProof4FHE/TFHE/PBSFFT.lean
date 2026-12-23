module

public import FormalProof4FHE.TFHE.PBSSpectrum

@[expose] public section

/-!
# Sufficient accuracy of a numerical negacyclic product

The contract bounds the two transforms in the Euclidean norm, the
pointwise multiply-accumulate by the sum of product magnitudes and the
inverse by the normalized sum of magnitudes. These are deterministic
hypotheses on the numerical library. No independence of numerical errors
is used. The final conversion may round or truncate toward zero.
-/

open scoped ComplexConjugate

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier

noncomputable section

def mass (x : Spectrum) := ∑ k, ‖x k‖

structure Energy (x : Spectrum) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : (∑ k, ‖x k‖^2) ≤ (1024*A)^2

variable {x y : Spectrum} {A B ε : ℝ}

theorem transform_energy {a : Poly} (ha : ∀ i, |(a i:ℝ)| ≤ A) : Energy (transform a) A := by
  refine ⟨(abs_nonneg _).trans (ha 0), ?_⟩
  rw [parseval]
  have h : (∑ i, (a i:ℝ)^2) ≤ ∑ _i : Index, A^2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) _
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1024)).trans_eq ?_
  simp [Index]
  ring

theorem Energy.pair (hx : Energy x A) (hy : Energy y B) :
    (∑ k, ‖x k‖ * ‖y k‖) ≤ (1024*A)*(1024*B) := by
  have ha := hx.nonneg
  have hb := hy.nonneg
  apply le_of_sq_le_sq _ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)).trans ?_
  rw [mul_pow]
  exact mul_le_mul hx.bound hy.bound (by positivity) (sq_nonneg _)

theorem Energy.add (hx : Energy x A) (hy : Energy y B) : Energy (x+y) (A+B) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg, ?_⟩
  calc
    _ ≤ ∑ k, (‖x k‖ + ‖y k‖)^2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ = (∑ k, ‖x k‖^2) + 2*(∑ k, ‖x k‖*‖y k‖) + ∑ k, ‖y k‖^2 := by
      simp only [add_sq, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith only [hx.bound, hx.pair hy, hy.bound]

/-- Forward error measured relative to the input coefficient bound. -/
structure Forward (a : Poly) (z : Spectrum) (A ε : ℝ) : Prop where
  source : ∀ i, |(a i:ℝ)| ≤ A
  error : Energy (z - transform a) (ε*A)

theorem Forward.energy {a : Poly} (h : Forward a x A ε) : Energy x ((1+ε)*A) := by
  rw [add_mul, one_mul]
  have ha := (transform_energy h.source).add h.error
  rwa [add_sub_cancel] at ha

theorem Forward.product {a b : Poly} (hx : Forward a x A ε) (hy : Forward b y B ε) :
    (∑ k, ‖x k * y k - transform a k * transform b k‖) ≤
      1024^2 * A * B * ((1+ε)^2 - 1) := by
  calc
    _ ≤ ∑ k, (‖(x - transform a) k‖ * ‖y k‖ +
        ‖transform a k‖ * ‖(y - transform b) k‖) := by
      apply Finset.sum_le_sum
      intro k _
      have h : x k * y k - transform a k * transform b k =
          (x - transform a) k * y k + transform a k * (y - transform b) k := by
        simp only [Pi.sub_apply]
        ring
      rw [h, ← norm_mul, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add (hx.error.pair hy.energy)
        ((transform_energy hx.source).pair hy.error)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] {a b : ι → Poly} {X Y : ι → Spectrum}

def scale (ι : Type*) [Fintype ι] (A B : ℝ) := Fintype.card ι * (1024:ℝ)^2 * A * B

def products (X Y : ι → Spectrum) (k : Index) : ℝ := ∑ i, ‖X i k‖ * ‖Y i k‖

theorem products_bound (hx : ∀ i, Forward (a i) (X i) A ε)
    (hy : ∀ i, Forward (b i) (Y i) B ε) :
    (∑ k, products X Y k) ≤ scale ι A B * (1+ε)^2 := by
  unfold products
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (hx i).energy.pair (hy i).energy)).trans_eq ?_
  simp [scale]
  ring

theorem dot_mass (X Y : ι → Spectrum) : mass (dotFD X Y) ≤ ∑ k, products X Y k := by
  apply Finset.sum_le_sum
  intro k _
  unfold dotFD products
  simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => X i k * Y i k)

theorem dot_error (hx : ∀ i, Forward (a i) (X i) A ε)
    (hy : ∀ i, Forward (b i) (Y i) B ε) :
    mass (dotFD X Y - dotFD (transform ∘ a) (transform ∘ b)) ≤
      scale ι A B * ((1+ε)^2 - 1) := by
  unfold mass
  simp only [Pi.sub_apply, dotFD, Function.comp_apply, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    norm_sum_le Finset.univ (fun i => X i k * Y i k - transform (a i) k * transform (b i) k)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (hx i).product (hy i))).trans_eq ?_
  simp [scale]
  ring

theorem mass_sub (x y : Spectrum) : mass x ≤ mass (x-y) + mass y := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_le_norm_sub_add (x i) (y i)

theorem inverse_bound (x y : Spectrum) (j : Index) :
    |inverse x j - inverse y j| ≤ mass (x-y)/1024 := by
  rw [inverse, inverse, ← sub_div, ← Complex.sub_re, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1024)]
  refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [← sub_mul, norm_mul, Complex.norm_conj, norm_basis, mul_one, mass, Pi.sub_apply]

theorem inverse_le (x : Spectrum) (j : Index) : |inverse x j| ≤ mass x / 1024 := by
  simpa [inverse] using inverse_bound x 0 j

theorem spectrum_bound {z : Spectrum} (hx : ∀ i, Forward (a i) (X i) A ε)
    (hy : ∀ i, Forward (b i) (Y i) B ε)
    (hd : ∀ k, ‖z k - dotFD X Y k‖ ≤ ε * products X Y k) (he : 0 ≤ ε) :
    mass z ≤ scale ι A B * (1+ε)^3 := by
  have hp := products_bound hx hy
  have ha : mass (z - dotFD X Y) ≤ ε * (scale ι A B * (1+ε)^2) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hd k)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hp he
  exact ((mass_sub _ _).trans (add_le_add ha
    ((dot_mass X Y).trans hp))).trans_eq (by ring)

/-- Accuracy hypotheses on one block of products, at one output
coefficient. The dot condition uses the actual spectra entering the
multiply-accumulate. The inverse condition uses the resulting spectrum.
The converted integer is an unwrapped lift before low-word reduction. -/
structure Approx (a b : ι → Poly) (A B ε : ℝ) (j : Index) (converted : ℤ)
    (conv : Conversion := .unit) where
  left : ι → Spectrum
  right : ι → Spectrum
  combined : Spectrum
  result : ℝ
  left_ok : ∀ i, Forward (a i) (left i) A ε
  right_ok : ∀ i, Forward (b i) (right i) B ε
  dot_ok : ∀ k, ‖combined k - dotFD left right k‖ ≤ ε * products left right k
  inverse_ok : |result - inverse combined j| ≤ ε * mass combined / 1024
  conversion : |(converted:ℝ) - result| ≤ conv.radius

variable {j : Index} {converted : ℤ} {conv : Conversion}

theorem Approx.combined_bounds (q : Approx a b A B ε j converted conv) (he : 0 ≤ ε) :
    mass q.combined ≤ scale ι A B * (1+ε)^3 ∧
    mass (q.combined - dotFD (transform ∘ a) (transform ∘ b)) ≤
      scale ι A B * ((1+ε)^3 - 1) := by
  have hp := products_bound q.left_ok q.right_ok
  have ha : mass (q.combined - dotFD q.left q.right) ≤ ε * (scale ι A B * (1+ε)^2) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => q.dot_ok k)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hp he
  constructor
  · exact spectrum_bound q.left_ok q.right_ok q.dot_ok he
  · have h := mass_sub (q.combined - dotFD (transform ∘ a) (transform ∘ b))
      (dotFD q.left q.right - dotFD (transform ∘ a) (transform ∘ b))
    rw [sub_sub_sub_cancel_right] at h
    exact (h.trans (add_le_add ha (dot_error q.left_ok q.right_ok))).trans_eq (by ring)

def allowance (rows : ℕ) (A B ε : ℝ) (conv : Conversion := .unit) : ℝ :=
  rows * 1024 * A * B * ((1+ε)^4-1) + conv.radius

theorem Approx.error (q : Approx a b A B ε j converted conv) (he : 0 ≤ ε) :
    |((converted - ∑ i, convolution (a i) (b i) j : ℤ):ℝ)| ≤
      allowance (Fintype.card ι) A B ε conv := by
  obtain ⟨hm,hd⟩ := q.combined_bounds he
  rw [Int.cast_sub, ← inverse_exact]
  refine (abs_sub_le _ q.result _).trans (add_le_add q.conversion
    ((abs_sub_le _ (inverse q.combined j) _).trans (add_le_add
      (q.inverse_ok.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm he) (by norm_num)))
      ((inverse_bound _ _ _).trans (div_le_div_of_nonneg_right hd (by norm_num)))))) |>.trans_eq ?_
  unfold allowance scale
  ring

/-- Discreteness permits using the integer just below a strict upper bound. -/
theorem Approx.integer_error (q : Approx a b A B ε j converted conv) (he : 0 ≤ ε) {cap : ℕ}
    (h : allowance (Fintype.card ι) A B ε conv < cap + 1) :
    |converted - ∑ i, convolution (a i) (b i) j| ≤ (cap : ℤ) := by
  have hi : |converted - ∑ i, convolution (a i) (b i) j| < (cap : ℤ) + 1 := by
    exact_mod_cast (q.error he).trans_lt h
  omega

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier
