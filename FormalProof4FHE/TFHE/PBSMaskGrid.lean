module

public import FormalProof4FHE.TFHE.PBSMaskImage
public import FormalProof4FHE.TFHE.PBSUniform

@[expose] public section

/-!
# A finite bound for the 14-bit rounding sawtooth

A uniform translation by eight visits a grid with 2048 points in each
rounding period. The actual differences may deviate from this grid by
34 word units (98 for the first coarse grid) in either direction, even adversarially. Start each cell
below the earliest possible tie, then use a one-sided upper envelope.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Words.Fourier
open scoped Fin.CommRing BigOperators

noncomputable section

variable {α : Type*}

/-- The comparison vector need only transform under permutations of one
fresh block. Perturbations may vary with both the block and the translation. -/
def Spreads (f : α → Poly) (step : ℤ := 128) (err : ℤ := 34) : Prop :=
  ∃ g : α → Poly, ∀ z : Poly, ∃ e : Equiv.Perm α, ∀ a i, ∃ δ : ℤ,
    |δ| ≤ err ∧ f (e a) i ≡ g a i + step * z i + δ [ZMOD 2^32]

def score (w x : Poly) : ℝ :=
  ∑ i, ((w i:ℝ) * roundingError (x i) 14) / 262144

def NearZero (x : Poly) : Prop := ∀ i, ∃ v : ℤ, |v| ≤ 8192 ∧ x i ≡ v [ZMOD 2^32]

abbrev Cell := Fin 2048

/-- Translate the grid down by the perturbation and one extra unit for signed ties. -/
private def cell (d x : ℤ) : Equiv.Perm Cell :=
  Equiv.addLeft (((x - (d+1) + 8192) / 8 : ℤ) : Cell)

private def tilt (k : Cell) : ℝ := ((k.val:ℝ) - 1024) / 32768

private def upper (d w x : ℤ) (y : Cell) : ℝ :=
  if w = 0 then 0 else (9+2*(d:ℝ))/262144 + tilt (cell d (w*x) y)

private theorem cell_mod (d x : ℤ) (y : Cell) :
    ((cell d x y).val:ℤ) = ((x - (d+1) + 8192) / 8 + y.val) % 2048 := by
  change ((((((x - (d+1) + 8192) / 8 : ℤ) : Cell) + y).val : ℕ) : ℤ) = _
  rw [Fin.val_add, Fin.val_intCast, Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  norm_num [Int.add_emod]

private theorem sawtooth (d w x v δ : ℤ) (hw : |w| ≤ 1) (hn : w ≠ 0) (hδ : |δ| ≤ d)
    (y : Cell) (hv : v ≡ x + 8 * (w * y.val) + δ [ZMOD 2^32]) :
    w * roundingError v 14 ≤ 8 * (cell d (w*x) y).val - 8192 + (9+2*d:ℤ) := by
  rw [cell_mod]
  rw [abs_le] at hw hδ
  rcases (show w = 1 ∨ w = -1 by omega) with rfl|rfl <;>
    norm_num [roundingError, halfStep, Int.ModEq] at hv ⊢ <;> omega

private theorem upper_le (d w x v δ : ℤ) (hw : |w| ≤ 1) (hδ : |δ| ≤ d)
    (y : Cell) (hv : v ≡ x + 8 * (w * y.val) + δ [ZMOD 2^32]) :
    (w:ℝ) * roundingError v 14 / 262144 ≤ upper d w x y := by
  unfold upper
  split
  · subst w; norm_num
  next hn =>
    have h := (Int.cast_le (R := ℝ)).mpr (sawtooth d w x v δ hw hn hδ y hv)
    push_cast at h
    unfold tilt
    linarith

/-- Retain the quadratic Taylor coefficient, bounding the remainder
by x²/144 throughout the signed grid. -/
private theorem exp_small {x : ℝ} (h : |x| ≤ 1/32) :
    Real.exp x ≤ 1 + x + 73/144*x^2 := by
  have ht := (abs_le.mp (Real.exp_bound (h.trans (by norm_num))
    (show (0:ℕ) < 3 by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have hr := mul_le_mul_of_nonneg_left h (sq_nonneg |x|)
  rw [pow_succ |x| 2, sq_abs] at ht
  rw [sq_abs] at hr
  linarith

/-- The mean of the unshifted grid is negative. Keep this term to
avoid charging the whole cell width as a bias. -/
private theorem grid_mgf : (𝔼 k : Cell, Real.exp (tilt k)) ≤
    Real.exp (444/1000000 - 77/262144) := by
  have h (k : Cell) : |tilt k| ≤ 1/32 := by
    have hk : (k.val:ℝ) < 2048 := by exact_mod_cast k.isLt
    rw [tilt, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have h' (k : Cell) : Real.exp (tilt k) ≤ 1 + ((k.val:ℝ)-1024)/32768 +
      73/144 * (((k.val:ℝ)^2 - 2048*k.val + 1048576)/1073741824) := by
    refine (exp_small (h k)).trans_eq ?_
    unfold tilt
    ring
  have hs : (∑ k : Cell, (k.val:ℝ)) = 2096128 := by
    exact_mod_cast (show (∑ k : Cell, k.val) = 2096128 by
      rw [Fin.sum_univ_eq_sum_range (fun i => i) 2048, Finset.sum_range_id])
  have hq : (∑ k : Cell, (k.val:ℝ)^2) = 2861214720 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)^2) 2048]
    have hsum (n : ℕ) : 6 * (∑ i ∈ Finset.range n, (i:ℝ)^2) =
        n * ((n:ℝ)-1) * (2*n-1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
        ring
    apply mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0)
    rw [hsum]
    norm_num
  refine (Finset.expect_le_expect (fun k _ => h' k)).trans (le_trans ?_ (Real.add_one_le_exp _))
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hq, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem upper_mgf (d w x : ℤ) (hw : |w| ≤ 1) :
    (𝔼 y, Real.exp (upper d w x y)) ≤
      Real.exp (|(w:ℝ)| * (444/1000000 + ((d:ℝ)-34)/131072)) := by
  by_cases h : w = 0
  · simp [upper, h]
  have hw' : |(w:ℝ)| = 1 := by
    exact_mod_cast (show |w| = 1 by have := abs_pos.mpr h; omega)
  have hp := Fintype.expect_equiv (cell d (w*x)) (fun y => Real.exp (tilt (cell d (w*x) y)))
    (fun k => Real.exp (tilt k)) (fun _ => rfl)
  rw [hw', one_mul, show (444:ℝ)/1000000 + ((d:ℝ)-34)/131072 =
    (9+2*(d:ℝ))/262144 + (444/1000000 - 77/262144) by ring]
  simp only [upper, ite_eq_right h, Real.exp_add, ← Finset.mul_expect, hp]
  exact mul_le_mul_of_nonneg_left grid_mgf (Real.exp_pos _).le

def exponent (w : Poly) : ℝ := (∑ j, |(w j : ℝ)|) * (444/1000000)

theorem exponent_nonneg (w : Poly) : 0 ≤ exponent w := by unfold exponent; positivity

variable [Fintype α] [Nonempty α]

theorem Spreads.grid {f : α → Poly} {d : ℤ} (h : Spreads f 8 d) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp (score w (f a))) ≤
      Real.exp ((∑ j, |(w j:ℝ)|) * (444/1000000 + ((d:ℝ)-34)/131072)) := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Index → Cell => hg (fun j => w j * (y j).val)
  apply perm_bound _ e
  intro a
  rw [Finset.sum_mul]
  refine le_trans ?_ (exp_product_le (fun i => upper d (w i) (g a i))
    (fun i => upper_mgf d _ _ (hw i)))
  apply Finset.expect_le_expect
  intro y _
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨δ, hδ, hv⟩ := he y a i
  exact upper_le _ _ _ _ _ (hw i) hδ (y i) hv

theorem Spreads.mgf {f : α → Poly} (h : Spreads f 8) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp (score w (f a))) ≤ Real.exp (exponent w) := by
  simpa [exponent] using h.grid w hw

/-- Before the first live update, only a coarse translation is guaranteed.
Rounding the requested displacement to 128 costs at most 64 units. -/
theorem Spreads.coarse {f : α → Poly} (h : Spreads f) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp (score w (f a))) ≤ Real.exp (exponent w + 1/2) := by
  have hf : Spreads f 8 98 := by
    obtain ⟨g,hg⟩ := h
    refine ⟨g, fun z => ?_⟩
    obtain ⟨e,he⟩ := hg (fun j => (z j+8)/16)
    refine ⟨e, fun a i => ?_⟩
    obtain ⟨δ,hd,hv⟩ := he a i
    refine ⟨128*((z i+8)/16) + δ - 8*z i, ?_, ?_⟩
    · rw [abs_le] at hd ⊢; omega
    · convert hv using 1; ring
  have hs : (∑ i, |(w i:ℝ)|) ≤ 1024 := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => by exact_mod_cast hw i)).trans ?_
    simp [Index]
  refine (hf.grid w hw).trans (Real.exp_le_exp.mpr ?_)
  unfold exponent
  push_cast
  linarith

omit [Nonempty α] in
private theorem unique_average (p : α → Prop) (h : ∀ x y, p x → p y → x = y)
    (hc : 2^64 ≤ Fintype.card α) :
    (𝔼 x, flag (p x)) ≤ 1 / 2^64 := by
  classical
  have hs : (∑ x, flag (p x)) ≤ 1 := by
    by_cases hp : ∃ x, p x
    · obtain ⟨x,hx⟩ := hp
      rw [Finset.sum_eq_single x, flag_true hx]
      · intro y _ hy
        exact flag_false fun hpy => hy (h y x hpy hx)
      · simp
    · simp [flag_false (not_exists.mp hp _)]
  rw [Fintype.expect_eq_sum_div_card]
  exact div_le_div₀ (by norm_num) hs (by norm_num) (by exact_mod_cast hc)

set_option exponentiation.threshold 1024
def Flat (x : Poly) : Prop := ∀ i, ((x i + 8192) / 16384) % 4 = 0

/-- The two translations differ by two low digits. Even after perturbation
at most one can yield a multiple of four at a given coordinate. -/
theorem Spreads.flat {f : α → Poly} (h : Spreads f) :
    (𝔼 a, flag (Flat (f a))) ≤ 1 / 2^64 := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Index → Fin 2 => hg (fun j => 256 * (y j).val)
  apply perm_bound _ e
  intro a
  apply unique_average
  · intro y z hy hz
    funext i
    apply Fin.ext
    obtain ⟨δ, hδ, hv⟩ := he y a i
    obtain ⟨ε, hε, hw⟩ := he z a i
    have h1 := hy i
    have h2 := hz i
    rw [abs_le] at hδ hε
    norm_num [Int.ModEq] at hv hw
    omega
  · simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by decide)

set_option exponentiation.threshold 1024 in
/-- Coarse translations are 65536 units apart. At most one can bring
every coefficient into the zero digit cell, including the perturbation. -/
theorem Spreads.near {f : α → Poly} (h : Spreads f) :
    (𝔼 a, flag (NearZero (f a))) ≤ 1 / 2^64 := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Index → Fin 65536 => hg (fun j => 512 * (y j).val)
  apply perm_bound _ e
  intro a
  apply unique_average
  · intro y z hy hz
    funext i
    apply Fin.ext
    obtain ⟨δ, hδ, hv⟩ := he y a i
    obtain ⟨ε, hε, hw⟩ := he z a i
    obtain ⟨t, ht, hu⟩ := hy i
    obtain ⟨v, hq, hp⟩ := hz i
    have h1 := (hv.symm.trans hu)
    have h2 := (hw.symm.trans hp)
    rw [abs_le] at hδ hε ht hq
    norm_num [Int.ModEq] at h1 h2
    omega
  · apply le_trans (show (2:ℕ)^64 ≤ 65536^4 by decide)
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by decide)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
