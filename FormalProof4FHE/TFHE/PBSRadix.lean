module

public import FormalProof4FHE.TFHE.PBSRoundoff

@[expose] public section

/-!
# Rounded radix-four and radix-two data flow for the 512-point transform

The exact small roots below are signs and quarter turns. After grouping
the strided lanes by the low frequency digit, one pass recurses on four
smaller vectors. This describes the Stockham permutation without the
choice of AVX lane width or intermediate buffer.
-/

open scoped ComplexConjugate

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

variable {w : ℤ} {q : ℕ}

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_quarter : turn 512 = Complex.I := by
  rw [turn, ← Complex.exp_pi_div_two_mul_I]
  congr 1
  norm_num
  ring

/-- The base of a four-term transform is just multiplication by ±i. -/
theorem Stride.quarter (hw : Stride w 4) :
    turn w = Complex.I ∨ turn w = -Complex.I := by
  unfold Stride at hw
  norm_num at hw
  rcases show w = 512 ∨ w = -512 by omega with rfl|rfl
  · exact Or.inl turn_quarter
  · right
    rw [← conj_turn, turn_quarter, Complex.conj_I]

theorem Stride.half (hw : Stride w 2) : turn w = -1 := by
  unfold Stride at hw
  norm_num at hw
  rcases show w = 1024 ∨ w = -1024 by omega with rfl|rfl
  · exact turn_half
  · rw [← conj_turn, turn_half, map_neg, map_one]

theorem phase_pow (w : ℤ) (n : ℕ) : turn (w*n) = turn w ^ n := by
  rw [mul_comm, turn_mul]

theorem split_two (w : ℤ) (x : Vec 2) (m : Fin 2) :
    dft w x m = x 0 + turn (w*m.val)*x 1 := by
  simp [dft, Fin.sum_univ_two, turn_zero, mul_comm]

theorem split_four (w : ℤ) (x : Vec 4) (m : Fin 4) :
    let r := turn (w*m.val)
    dft w x m = x 0 + r^2*x 2 + r*(x 1 + r^2*x 3) := by
  dsimp only [dft]
  simp_rw [phase_pow (w * m.val)]
  simp [Fin.sum_univ_succ]
  ring

namespace Engine

variable (f : Engine)

def four (w : ℤ) (x : Vec 4) (m : Fin 4) : ℂ :=
  let r := turn (w*m.val)
  f.pair (f.pair (x 0 + r^2*x 2) + r*f.pair (x 1 + r^2*x 3))

def radix4 (w : ℤ) (x : Vec (4*q)) (m : Fin 4) (j : Fin q) : ℂ :=
  let z := f.four (w*q) (block x j) m
  if m.val = 0 ∨ (j.val = 0 ∧ q ≠ 128) then z
  else f.cmul z (f.coeff (w*m.val*j.val))

def radix2 (w : ℤ) (x : Vec (2*1)) (m : Fin 2) (j : Fin 1) : ℂ :=
  let b : Vec 2 := block x j
  f.pair (b 0 + turn (w*m.val)*b 1)

/-- Interleave the recursively transformed lanes. -/
def layer (next : ℤ → Vec q → Vec q) (w : ℤ) (x : Vec (4*q)) : Vec (4*q) :=
  fun k =>
    let d := (dest 4 q).symm k
    next (w*4) (f.radix4 w x d.1) d.2

def last (w : ℤ) (x : Vec (2*1)) : Vec (2*1) :=
  fun k =>
    let d := (dest 2 1).symm k
    f.radix2 w x d.1 d.2

def passes : ℤ → Packed → Packed :=
  f.layer (f.layer (f.layer (f.layer f.last)))

def encode (a : Poly) : Packed :=
  f.passes 4 fun i => f.cmul (pack a i) (f.coeff i.val)

def decode (z : Packed) (j : Index) : ℝ :=
  unpack j (f.cmul (f.passes (-4) z (index j)) (f.coeff (-(index j).val : ℤ) / 512))

end Engine

namespace Arithmetic

open Engine

variable (f : Arithmetic)

theorem four_tight (w : ℤ) (x : Vec 4) (m : Fin 4) :
    ‖f.four w x m - dft w x m‖ ≤ twoRounds*total x := by
  let r := turn (w*m.val)
  have hr : ‖r‖ = 1 := norm_turn _
  have h (a b : ℂ) : ‖a + r^2*b‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le a _).trans_eq ?_
    rw [norm_mul, norm_pow, hr, one_pow, one_mul]
  have hp (a b : ℂ) : ‖f.pair (a + r^2*b) - (a + r^2*b)‖ ≤ u*(‖a‖ + ‖b‖) :=
    (f.pair_error _).trans (mul_le_mul_of_nonneg_left (h a b) u_pos.le)
  have ht : total x = (‖x 0‖ + ‖x 2‖) + (‖x 1‖ + ‖x 3‖) := by
    simp [total, Fin.sum_univ_succ]
    ring
  rw [split_four, ht]
  refine f.pair_tree_tight _ _ _ _ (h _ _) ?_ (hp _ _) ?_
  · rw [norm_mul, norm_turn, one_mul]
    exact h _ _
  · rw [← mul_sub, norm_mul, norm_turn, one_mul]
    exact hp _ _

theorem radix4_at {δ : ℝ} (hd : stageTol ≤ δ) (w : ℤ) (x : Vec (4*q)) : Stage δ w x (f.radix4 w x) := by
  intro m j
  have h := f.four_tight (w*q) (block x j) m
  unfold radix4 pass
  dsimp only
  split
  · rename_i ha
    have hk : w*m.val*j.val = 0 := by rcases ha with h|⟨h,_⟩ <;> simp [h]
    rw [hk, turn_zero, mul_one]
    exact h.trans (mul_le_mul_of_nonneg_right (le_trans (by norm_num [twoRounds,u,stageTol]) hd) (total_nonneg _))
  · exact (f.butterfly_tight _ _ _ (dft_le _ _ _) h).trans
      (mul_le_mul_of_nonneg_right hd (total_nonneg _))

theorem radix2_at {δ : ℝ} (hd : stageTol ≤ δ) (w : ℤ) (x : Vec (2*1)) : Stage δ w x (f.radix2 w x) := by
  intro m j
  have hj : j.val = 0 := by omega
  rw [pass, hj, Nat.cast_zero, mul_zero, turn_zero, mul_one, Nat.cast_one, mul_one]
  have h := f.pair_error (dft w (block x j) m)
  refine le_trans ?_ (mul_le_mul (show u ≤ δ from le_trans (by norm_num [u,stageTol]) hd)
    (dft_le w (block x j) m) (norm_nonneg _) ((by norm_num [stageTol] : 0 ≤ stageTol).trans hd))
  simpa only [split_two, radix2] using h

theorem layer_at {δ : ℝ} (hd : stageTol ≤ δ) {d : ℕ} {next : ℤ → Vec q → Vec q}
    (h : ∀ w x, Network δ d w x (next w x)) (w : ℤ) (x : Vec (4*q)) :
    Network δ (d+1) w x (f.layer next w x) := by
  refine Network.step _ (.inl rfl) (f.radix4_at hd w x) ?_
  intro m
  simpa only [layer, Equiv.symm_apply_apply, Nat.cast_ofNat] using h (w*4) (f.radix4 w x m)

theorem last_at {δ : ℝ} (hd : stageTol ≤ δ) (w : ℤ) (x : Vec (2*1)) : Network δ 1 w x (f.last w x) := by
  refine Network.step _ (.inr rfl) (f.radix2_at hd w x) ?_
  intro m
  simpa only [last, Equiv.symm_apply_apply, Nat.cast_ofNat] using
    Network.done (δ := δ) (w*2) (f.radix2 w x m)

theorem passes_at {δ : ℝ} (hd : stageTol ≤ δ) (w : ℤ) (x : Packed) : Network δ 5 w x (f.passes w x) :=
  f.layer_at hd (f.layer_at hd (f.layer_at hd (f.layer_at hd (f.last_at hd)))) w x

def encode_at {δ : ℝ} (hd : stageTol ≤ δ) (a : Poly) : Encode δ a (f.encode a) where
  twisted i := f.cmul (pack a i) (f.coeff i.val)
  initial i := (f.twist_error _ _).trans (mul_le_mul_of_nonneg_right
    (le_trans (by norm_num [stageTol,dotTol]) hd) (norm_nonneg _))
  passes := f.passes_at hd _ _

def decode_at {δ : ℝ} (hd : stageTol ≤ δ) (z : Packed) (j : Index) : Decode δ z j (f.decode z j) where
  raw := f.passes (-4) z
  passes := f.passes_at hd _ _
  final_twist := by
    have hu (v : ℂ) : unpack j v / 512 = unpack j (v / 512) := by
      unfold unpack
      split <;> simp
    rw [hu]
    exact (unpack_sub _ _ _).trans ((f.scaled_error _ _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (by norm_num [stageTol,dotTol]) hd) (norm_nonneg _)) (by norm_num)))

theorem stage_le : stageTol ≤ butterflyTol := by norm_num [stageTol, butterflyTol]

-- Specialize the sharper network estimate to the original public tolerance.
theorem four_error (w : ℤ) (x : Vec 4) (m : Fin 4) :
    ‖f.four w x m - dft w x m‖ ≤ 3*u*total x :=
  (f.four_tight w x m).trans (mul_le_mul_of_nonneg_right
    (by norm_num [twoRounds,u]) (total_nonneg _))

theorem radix4_ok (w : ℤ) (x : Vec (4*q)) : Stage butterflyTol w x (f.radix4 w x) :=
  f.radix4_at stage_le w x

theorem radix2_ok (w : ℤ) (x : Vec (2*1)) : Stage butterflyTol w x (f.radix2 w x) :=
  f.radix2_at stage_le w x

theorem layer_ok {d : ℕ} {next : ℤ → Vec q → Vec q}
    (h : ∀ w x, Network butterflyTol d w x (next w x)) (w : ℤ) (x : Vec (4*q)) :
    Network butterflyTol (d+1) w x (f.layer next w x) :=
  f.layer_at stage_le h w x

theorem last_ok (w : ℤ) (x : Vec (2*1)) : Network butterflyTol 1 w x (f.last w x) :=
  f.last_at stage_le w x

theorem passes_ok (w : ℤ) (x : Packed) : Network butterflyTol 5 w x (f.passes w x) :=
  f.passes_at stage_le w x

def encode_ok (a : Poly) : Encode butterflyTol a (f.encode a) := f.encode_at stage_le a

def decode_ok (z : Packed) (j : Index) : Decode butterflyTol z j (f.decode z j) :=
  f.decode_at stage_le z j

end Arithmetic

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
