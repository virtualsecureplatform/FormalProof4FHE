module

public import FormalProof4FHE.TFHE.PBSSpectrum

@[expose] public section

/-!
# Factorization and energy of a Stockham pass

The stride `w` is signed and measured in turns of pi/1024. For a
512-point transform the initial stride is +4 or -4. A radix-r pass
reads positions j+q*h in each remaining block and contributes the
least significant frequency digit m. Subsequent passes have stride
w*r and size q. This describes the data flow independently of SIMD
lane layout and of the choice of scratch buffer.
-/

open scoped ComplexConjugate

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℂ

variable {n r q : ℕ} {w : ℤ} {ι : Type*} [Fintype ι]

def power (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

def total (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖

theorem power_nonneg (x : ι → ℂ) : 0 ≤ power x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem total_nonneg (x : ι → ℂ) : 0 ≤ total x := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem power_add {x y : ι → ℂ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : power x ≤ a^2*c) (hy : power y ≤ b^2*c) : power (x+y) ≤ (a+b)^2*c := by
  have h : (∑ i, ‖x i‖ * ‖y i‖) ≤ a*b*c := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)).trans ?_
    exact (mul_le_mul hx hy (power_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ i, (‖x i‖ + ‖y i‖)^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ = power x + 2*(∑ i, ‖x i‖ * ‖y i‖) + power y := by
      simp only [add_sq, mul_assoc, power, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith only [hx,hy,h]

theorem total_sq (x : Vec n) : (total x)^2 ≤ n * power x := by
  simpa only [total, one_mul, one_pow, power, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => ‖x i‖)

/-- One positive or negative full turn over the block. -/
def Stride (w : ℤ) (n : ℕ) := w*n = 2048 ∨ w*n = -2048

theorem Stride.factor (h : Stride w (r*q)) : Stride (w*r) q := by
  simpa only [Stride, Int.natCast_mul, mul_assoc] using h

theorem Stride.flip (h : Stride w (r*q)) : Stride (w*q) r := by
  rw [Nat.mul_comm] at h
  exact h.factor

theorem Stride.period (h : Stride w n) (z : ℤ) : turn (w*n*z) = 1 := by
  rcases h with h | h
  · rw [h, turn_full]
  · rw [h, neg_mul, ← mul_neg, turn_full]

def dft (w : ℤ) (x : Vec n) : Vec n :=
  fun k => ∑ j, x j * turn (w*k.val*j.val)

theorem dft_sub (w : ℤ) (x y : Vec n) : dft w (x-y) = dft w x - dft w y := by
  funext k
  simp only [dft, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dft_le (w : ℤ) (x : Vec n) (k : Fin n) : ‖dft w x k‖ ≤ total x := by
  unfold dft total
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, norm_turn, mul_one]

theorem Stride.orthogonal (h : Stride w n) (i j : Fin n) :
    (∑ k : Fin n, turn (w*k.val*i.val) * conj (turn (w*k.val*j.val))) =
      if i = j then (n:ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_turn]
  rw [ite_eq_right hij]
  let d := (i.val:ℤ)-j.val
  have h1 : turn (w*d) ≠ 1 := by
    intro e
    have hw : w ≠ 0 := by intro hw; simp [Stride, hw] at h
    have hd : w*n ∣ w*d := by
      have hd := turn_one e
      rcases h with h | h <;> simpa [h] using hd
    obtain ⟨a,ha⟩ := Int.dvd_of_mul_dvd_mul_left hw hd
    have hn : 0 < (n:ℤ) := by omega
    unfold d at ha
    apply hij
    apply Fin.ext
    rcases lt_trichotomy a 0 with hl | he | hg
    · have := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hn.le
      omega
    · rw [he] at ha
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hn.le
      omega
  have hp : turn (w*d)^n = 1 := by
    rw [← turn_mul, show (n:ℤ)*(w*d) = w*n*d by ring, h.period]
  have hs : ∑ k : Fin n, turn (w*d)^k.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => turn (w*d)^k)]
    apply mul_right_cancel₀ (show turn (w*d)-1 ≠ 0 from sub_ne_zero.mpr h1)
    rw [geom_sum_mul, hp, sub_self, zero_mul]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hs
  rw [conj_turn, ← turn_add, ← turn_mul]
  congr 1
  unfold d
  ring

theorem Stride.energy (h : Stride w n) (x : Vec n) :
    power (dft w x) = n * power x := by
  have recov (j : Fin n) :
      (∑ k, dft w x k * conj (turn (w*k.val*j.val))) = (n:ℂ) * x j := by
    simp only [dft, Finset.sum_mul, mul_assoc (x _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h.orthogonal]
    simp [mul_comm]
  apply Complex.ofReal_injective
  have he (k : Fin n) : ((‖dft w x k‖^2 : ℝ):ℂ) =
      ∑ j, dft w x k * conj (turn (w*k.val*j.val)) * conj (x j) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    conv_lhs => rhs; rw [dft, map_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    ring
  unfold power
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, recov, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [Finset.mul_sum]

def dest (r q : ℕ) : Fin r × Fin q ≃ Fin (r*q) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm q r)))

theorem dest_val (m : Fin r) (v : Fin q) : (dest r q (m,v)).val = m.val + r*v.val :=
  finProdFinEquiv_apply_val (v,m)

def block (x : Vec (r*q)) (j : Fin q) : Vec r := fun h => x (finProdFinEquiv (h,j))

/-- Exact radix-r butterfly, then the Stockham twiddle. -/
def pass (w : ℤ) (x : Vec (r*q)) (m : Fin r) (j : Fin q) : ℂ :=
  dft (w*q) (block x j) m * turn (w*m.val*j.val)

theorem block_sum (x : Vec (r*q)) (f : ℂ → ℝ) :
    (∑ j : Fin q, ∑ h : Fin r, f (block x j h)) = ∑ i, f (x i) := by
  rw [Finset.sum_comm]
  simpa only [Fintype.sum_prod_type, block] using
    (finProdFinEquiv (m := r) (n := q)).sum_comp (fun i => f (x i))

theorem pass_energy (hw : Stride w (r*q)) (x : Vec (r*q)) :
    (∑ m, power (pass w x m : Vec q)) = r * power x := by
  simp only [power, pass, norm_mul, norm_turn, mul_one]
  rw [Finset.sum_comm]
  change (∑ j : Fin q, power (dft (w*q) (block x j : Vec r))) = _
  simp_rw [hw.flip.energy, ← Finset.mul_sum]
  exact congrArg ((r:ℝ) * ·) (block_sum x (fun z => ‖z‖^2))

theorem pass_le (w : ℤ) (x : Vec (r*q)) (m : Fin r) (j : Fin q) :
    ‖pass w x m j‖ ≤ total (block x j) := by
  rw [pass, norm_mul, norm_turn, mul_one]
  exact dft_le _ _ _

theorem factorization (hw : Stride w (r*q)) (x : Vec (r*q)) (m : Fin r) (v : Fin q) :
    dft w x (dest r q (m,v)) = dft (w*r) (pass w x m) v := by
  rw [dft, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, dft]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pass, dft, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [dest_val, finProdFinEquiv_apply_val, block, mul_assoc, mul_assoc, mul_assoc,
    ← turn_add, ← turn_add]
  have hp := hw.period ((v.val:ℤ)*h.val)
  push_cast at hp ⊢
  conv_rhs => rw [← mul_one (turn _), ← hp, ← turn_add]
  congr 2
  ring

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
