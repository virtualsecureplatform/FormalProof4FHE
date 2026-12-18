module

public import FormalProof4FHE.TFHE.PBSMaskImage
public import FormalProof4FHE.TFHE.PBSUniform

@[expose] public section

/-!
# A finite bound for the 14-bit rounding sawtooth

A uniform translation by 128 visits a grid with 128 points in each
rounding period. The actual differences may deviate from this grid by
34 word units in either direction, even adversarially. Start each cell
below the earliest possible tie, then use a one-sided upper envelope.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Words.Fourier
open scoped Fin.CommRing BigOperators

noncomputable section

variable {α : Type*}

/-- The comparison vector need only transform under permutations of one
fresh block. Perturbations may vary with both the block and the translation. -/
def Spreads (f : α → Poly) : Prop :=
  ∃ g : α → Poly, ∀ z : Poly, ∃ e : Equiv.Perm α, ∀ a i, ∃ δ : ℤ,
    |δ| ≤ 34 ∧ f (e a) i ≡ g a i + 128 * z i + δ [ZMOD 2^32]

def score (w x : Poly) : ℝ :=
  ∑ i, ((w i:ℝ) * roundingError (x i) 14) / 262144

def NearZero (x : Poly) : Prop := ∀ i, ∃ v : ℤ, |v| ≤ 8192 ∧ x i ≡ v [ZMOD 2^32]

abbrev Cell := Fin 128

/-- Start 35 below the nominal location to allow 34 units of error
and one more unit for ties when negating a rounded coefficient.
Each cell has 128 integer positions. -/
private def cell (x : ℤ) : Equiv.Perm Cell :=
  Equiv.addLeft (((x - 35 + 8192) / 128 : ℤ) : Cell)

private def tilt (k : Cell) : ℝ := ((k.val:ℝ) - 64) / 2048

private def upper (w x : ℤ) (y : Cell) : ℝ :=
  if w = 0 then 0 else 197/262144 + tilt (cell (w*x) y)

private theorem cell_mod (x : ℤ) (y : Cell) :
    ((cell x y).val:ℤ) = ((x - 35 + 8192) / 128 + y.val) % 128 := by
  change ((((((x - 35 + 8192) / 128 : ℤ) : Cell) + y).val : ℕ) : ℤ) = _
  rw [Fin.val_add, Fin.val_intCast, Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  norm_num [Int.add_emod]

/-- A cell can add at most 127 + 35 + 34 = 196 units above its
lower endpoint. We use 197 to include the reflected endpoint. -/
private theorem sawtooth (w x v δ : ℤ) (hw : |w| ≤ 1) (hn : w ≠ 0) (hδ : |δ| ≤ 34)
    (y : Cell) (hv : v ≡ x + 128 * (w * y.val) + δ [ZMOD 2^32]) :
    w * roundingError v 14 ≤ 128 * (cell (w*x) y).val - 8192 + (197:ℤ) := by
  rw [cell_mod]
  rw [abs_le] at hw hδ
  rcases (show w = 1 ∨ w = -1 by omega) with rfl|rfl <;>
    norm_num [roundingError, halfStep, Int.ModEq] at hv ⊢ <;> omega

private theorem upper_le (w x v δ : ℤ) (hw : |w| ≤ 1) (hδ : |δ| ≤ 34)
    (y : Cell) (hv : v ≡ x + 128 * (w * y.val) + δ [ZMOD 2^32]) :
    (w:ℝ) * roundingError v 14 / 262144 ≤ upper w x y := by
  unfold upper
  split
  · subst w; norm_num
  next hn =>
    have h := (Int.cast_le (R := ℝ)).mpr (sawtooth w x v δ hw hn hδ y hv)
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
    Real.exp (689/1024000 - 197/262144) := by
  have h (k : Cell) : |tilt k| ≤ 1/32 := by
    have hk : (k.val:ℝ) < 128 := by exact_mod_cast k.isLt
    rw [tilt, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have h' (k : Cell) : Real.exp (tilt k) ≤ 1 + ((k.val:ℝ)-64)/2048 +
      73/144 * (((k.val:ℝ)^2 - 128*k.val + 4096)/4194304) := by
    refine (exp_small (h k)).trans_eq ?_
    unfold tilt
    ring
  have hs : (∑ k : Cell, (k.val:ℝ)) = 8128 := by
    exact_mod_cast (show (∑ k : Cell, k.val) = 8128 by rw [← List.sum_ofFn]; decide +kernel)
  have hq : (∑ k : Cell, (k.val:ℝ)^2) = 690880 := by
    exact_mod_cast (show (∑ k : Cell, k.val^2) = 690880 by rw [← List.sum_ofFn]; decide +kernel)
  refine (Finset.expect_le_expect (fun k _ => h' k)).trans (le_trans ?_ (Real.add_one_le_exp _))
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hq, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem upper_mgf (w x : ℤ) (hw : |w| ≤ 1) :
    (𝔼 y, Real.exp (upper w x y)) ≤ Real.exp (|(w:ℝ)| * (689/1024000)) := by
  by_cases h : w = 0
  · simp [upper, h]
  have hw' : |(w:ℝ)| = 1 := by
    exact_mod_cast (show |w| = 1 by have := abs_pos.mpr h; omega)
  have hp := Fintype.expect_equiv (cell (w*x)) (fun y => Real.exp (tilt (cell (w*x) y)))
    (fun k => Real.exp (tilt k)) (fun _ => rfl)
  rw [hw', one_mul, show (689:ℝ)/1024000 = 197/262144 + (689/1024000 - 197/262144) by ring]
  simp only [upper, ite_eq_right h, Real.exp_add, ← Finset.mul_expect, hp]
  exact mul_le_mul_of_nonneg_left grid_mgf (Real.exp_pos _).le

/-- Only nonzero secret coefficients contribute to this exponent. -/
def exponent (w : Poly) : ℝ := (∑ j, |(w j : ℝ)|) * (689/1024000)

theorem exponent_nonneg (w : Poly) : 0 ≤ exponent w := by unfold exponent; positivity

variable [Fintype α] [Nonempty α]

/-- Exponential bound for one signed projection of all 1024 mask errors,
at tilt 16384 in turns. Arbitrary correlations in the perturbation are allowed. -/
theorem Spreads.mgf {f : α → Poly} (h : Spreads f) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp (score w (f a))) ≤ Real.exp (exponent w) := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Index → Cell => hg (fun j => w j * (y j).val)
  apply perm_bound _ e
  intro a
  refine le_trans ?_ ((exp_product_le (b := fun i => |(w i:ℝ)| * (689/1024000)) (fun i => upper (w i) (g a i))
    (fun i => upper_mgf _ _ (hw i))).trans ?_)
  · apply Finset.expect_le_expect
    intro y _
    apply Real.exp_le_exp.mpr
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨δ, hδ, hv⟩ := he y a i
    exact upper_le _ _ _ _ (hw i) hδ (y i) hv
  · apply Real.exp_le_exp.mpr
    rw [exponent, Finset.sum_mul]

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
