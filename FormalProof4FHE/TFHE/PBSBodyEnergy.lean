module

public import FormalProof4FHE.TFHE.PBSMaskEnergy

@[expose] public section

/-! The body is correlated with the mask. Its response to a fresh mask
translation is the same translation convolved with the high secret.
One coefficient of magnitude one lets us realize every even target. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

def ActiveKey (s : Setup stock) : Prop := ∃ j, |s.highKey j| = 1

namespace Body
variable (s : Setup stock) (x : Errors stock)

def row (i : RoundIdx) (W : Block) (z : Row stock) : Poly :=
  blockAt s x i W z.1 z.2 true

def ideal (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block) : Poly := fun j =>
  old true j + ((∑ z, mulPoly (digits a i old z) (row s x i W z) j) +
    product (decompose stock.bgBits stock.levels (difference a i old))
      (diagonal stock.bgBits stock.levels (selector (a.key i))) true j.val)

private theorem product_body (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block) (j : Index) :
    product (decompose stock.bgBits stock.levels (difference a i old))
      (fun b r => extend (blockAt s x i W b r)) true j.val =
      ∑ z, mulPoly (digits a i old z) (row s x i W z) j := by
  rw [Fintype.sum_prod_type]
  simp only [mulPoly_apply, convolution, value, digits, row, product, extend]

theorem advance_body (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block) :
    ∃ e : Poly, (∀ j, |e j| ≤ 17) ∧
      Congr (advance t s x a i old W true) (ideal s x a i old W + e) := by
  let n := (t.library stock).numerical s (stock_accuracy t) stock_caps
  let rows := blockAt s x i W
  refine ⟨n.cmux i a old (n.generated i rows) true, fun j => ?_, ?_⟩
  · have h := n.cmux_bound i a old (n.generated i rows) true j
    exact_mod_cast h
  · intro j
    have he : backend t s i a old (blockAt s x i W) true j =
        n.cmux i a old (n.generated i rows) true j := by
      change n.backend _ _ _ _ _ _ = _
      have hz (b r k) : n.gen i (blockAt s x i W) b r k = 0 := by
        have h := n.key_bound i rows b r k
        norm_num at h
        exact h
      simp [Numerical.backend, contribution, product, extend, bodies, hz, rows]
    unfold advance cmuxStep
    simp only [store, update, product_add, Pi.add_apply, extend_at, product_body,
      he, ideal]
    exact Int.emod_emod _ _

private theorem row_mod (i : RoundIdx) (W : Block) (z : Row stock) (j : Index) :
    row s x i W z j ≡ x (some (.inr (brNumber (p := stock) i z.1 z.2 j))) +
      mulPoly s.highKey (rowMask W z) j [ZMOD 2^32] :=
  by
    simp only [row, blockAt, encryptZero, ite_true, mulPoly_apply, convolution, value, rowMask, extend]
    exact Int.emod_emod _ _

theorem move_ideal (a : AddressData stock) (i : RoundIdx) (old : Stored)
    (r : Row stock) (u : Poly) (W : Block) :
    Congr (ideal s x a i old (moveRow r u W))
      (ideal s x a i old W + mulPoly (digits a i old r) (mulPoly s.highKey u)) := by
  intro j
  have hm (z : Row stock) : Congr (row s x i (moveRow r u W) z)
      (row s x i W z + (if z = r then mulPoly s.highKey u else 0)) := by
    have hv : Congr (rowMask (moveRow r u W) z) (rowMask W z + (if z = r then u else 0)) :=
      fun k => addWord_mod _ _
    intro k
    apply (row_mod s x i (moveRow r u W) z k).trans
    apply (((hv.mul_left s.highKey) k).add_left _).trans
    rw [map_add, apply_ite (mulPoly _), map_zero, Pi.add_apply, Pi.add_apply, ← add_assoc]
    exact ((row_mod s x i W z k).symm.add_right _)
  have hs := sum_modEq (fun z => ((hm z).mul_left (digits a i old z)) j)
  simp only [map_add, apply_ite (mulPoly _), map_zero, Pi.add_apply, ite_apply, Pi.zero_apply,
    Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hs
  simp only [ideal, Pi.add_apply]
  rw [add_assoc, add_right_comm _ _ (mulPoly _ (mulPoly s.highKey u) j)]
  exact (hs.add_right _).add_left _

private theorem translate (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored) (r : Row stock) (q : ℤ)
    (image : ∀ z, ∃ u, Congr (shiftDiff (angle a k) (mulPoly (digits a i old r) (mulPoly s.highKey u))) (q • z)) :
    Spreads (fun W => difference a k (advance t s x a i old W) true) q := by
  let m := angle a k
  refine ⟨fun W => shiftDiff m (ideal s x a i old W), fun z => ?_⟩
  obtain ⟨u, hu⟩ := image z
  refine ⟨moveRow r u, fun W l => ?_⟩
  obtain ⟨e,he,hc⟩ := advance_body t s x a i old (moveRow r u W)
  refine ⟨shiftDiff m e l, ?_, ?_⟩
  · rw [shiftDiff_apply, Pi.sub_apply, rot_apply, value]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_sign, one_mul]
    exact (add_le_add (he _) (he _)).trans (by decide)
  · dsimp only
    rw [diff_eq]
    apply (show _ ≡ _ [ZMOD 2^32] from Int.emod_emod _ _).trans
    apply ((hc.shifted m) l).trans
    rw [map_add, Pi.add_apply]
    apply Int.ModEq.add_right
    apply (((move_ideal s x a i old r u W).shifted m) l).trans
    rw [map_add, Pi.add_apply]
    apply Int.ModEq.add_left
    simpa only [Pi.smul_apply, smul_eq_mul] using hu l

theorem advance_spreads (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored)
    (hs : ActiveKey s) (hl : Live a i old) (hr : angle a k % 2048 ≠ 0) :
    Spreads (fun W => difference a k (advance t s x a i old W) true) 256 := by
  obtain ⟨r,j,hj⟩ := hl
  let d := digits a i old r
  let m := angle a k
  have hb : |d j| ≤ 32 := by
    have h := digits_small a i old r j
    have hn : maxDigit stock = 32 := by decide +kernel
    rw [hn] at h
    exact_mod_cast h
  apply translate t s x a i k old r 256
  intro z
  obtain ⟨l,hl⟩ := hs
  obtain ⟨v,hv⟩ := mask_image d j hj hb m hr z
  obtain ⟨u,hu⟩ := secret_image s.highKey l hl v
  refine ⟨u, fun n => (((hu.mul_left d).shifted m) n).trans ?_⟩
  rw [map_zsmul, map_zsmul, Pi.smul_apply, smul_eq_mul]
  have h := (hv n).mul_left 2
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc] at h
  exact h

end Body

def bodyBad (s : Setup stock) (t : Twiddles) (center : ℤ) (lut : LUT) (x : Errors stock) :=
  ∃ i r, 512000 < Energy.row r (s.diff (backend t s) center x lut i true)

namespace Trial
variable (p : Trial)

private theorem small_digit (r : Fin 3) (x y a : ℤ)
    (hx : x = 536870912 ∨ x = 3758096384) (hy : y = 536870912 ∨ y = 3758096384) :
    |signedDigit 6 3 ((sign a * x - y) % 2^32) r| ≤ 16 := by
  have hd : (sign a * x - y) % 2^32 = 0 ∨ (sign a * x - y) % 2^32 = 1073741824 ∨
      (sign a * x - y) % 2^32 = 3221225472 := by
    unfold sign
    split <;> rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide +kernel
  rcases hd with h|h|h <;> rw [h] <;> fin_cases r <;> decide +kernel

private theorem first_digit (a : AddressData stock) (lut : LUT) (i : RoundIdx)
    (r : Fin 3) (k : Index) :
    |signedDigit 6 3 (difference a i (firstAcc lut a) true k) r| ≤ 16 := by
  have hv (j : Index) : firstAcc lut a true j = 536870912 ∨ firstAcc lut a true j = 3758096384 := by
    simp only [firstAcc, store, shift, extend, table, ite_true, sign, encodeWord]
    split <;> split <;> decide +kernel
  rw [diff_eq, shiftDiff_apply, Pi.sub_apply, rot_apply, value]
  exact small_digit r _ _ _ (hv _) (hv _)

def bodyHeavy (j : RoundIdx) (r : Fin 3) (old : Stored) :=
  512000 < Energy.row r (difference p.addr j old true)

theorem body_zero (j : RoundIdx) (r : Fin 3) (old : Stored)
    (h : difference p.addr j old true = 0) : ¬p.bodyHeavy j r old := by
  have hz : signedDigit 6 3 0 r = 0 := signedDigit_zero _ _ (by decide) _
  simp [bodyHeavy, Energy.row, h, hz]

theorem bodyHeavy_step (hs : ActiveKey p.s) (j : RoundIdx) (r : Fin 3) (i : RoundIdx) (R : RingTape) :
    (𝔼 W, flag (p.bodyHeavy j r (p.state (Function.update R i W) (i.val+1)))) ≤
      flag (p.bodyHeavy j r (p.state R i.val)) + 1/2^68 := by
  simp only [state_resample]
  by_cases h : Live p.addr i (p.state R i.val)
  · by_cases hr : angle p.addr j % 2048 = 0
    · have he (u) : ¬p.bodyHeavy j r u := p.body_zero j r u (by rw [diff_trivial _ _ _ hr]; rfl)
      simp only [flag_false (he _), Fintype.expect_const]
      norm_num
    exact le_add_of_nonneg_of_le (flag_nonneg _) (Energy.row_tail256
      (Body.advance_spreads p.t p.s p.x p.addr i j _ hs h hr) r)
  simp only [p.idle R i _ h, Fintype.expect_const]
  exact le_add_of_nonneg_right (by norm_num)

theorem bodyHeavy_bound (hs : ActiveKey p.s) (j : RoundIdx) (r : Fin 3) (k : ℕ) (hk : k ≤ stock.n) :
    (𝔼 R, flag (p.bodyHeavy j r (p.state R k))) ≤ k * (1/2^68) := by
  induction k with
  | zero =>
    have h : ¬p.bodyHeavy j r (firstAcc p.lut p.addr) := by
      unfold bodyHeavy Energy.row
      apply not_lt.mpr
      refine le_trans (b := ∑ _ : Index, (16:ℝ)^2) ?_ ?_
      · apply Finset.sum_le_sum
        intro i _
        apply sq_le_sq.mpr
        rw [abs_of_pos (by norm_num : (0:ℝ)<16)]
        exact_mod_cast first_digit p.addr p.lut j r i
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
    simp only [state_zero, flag_false h, Fintype.expect_const, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    rw [refresh _ i]
    refine (Finset.expect_le_expect (fun R _ => p.bodyHeavy_step hs j r i R)).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (ih (Nat.le_of_succ_le hk)) _

theorem body_energy45 (hs : ActiveKey p.s) :
    (𝔼 R, flag (bodyBad (withRing p.s R) p.t p.center p.lut p.x)) ≤ 1/2^45 := by
  refine le_trans (b := 𝔼 R, ∑ j, ∑ r, flag (p.bodyHeavy j r (p.state R j.val))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    by_cases he : bodyBad (withRing p.s R) p.t p.center p.lut p.x
    · rw [flag_true he]
      obtain ⟨j,r,h⟩ := he
      have hv : p.bodyHeavy j r (p.state R j.val) := h
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => ∑ u, flag (p.bodyHeavy i u (p.state R i.val)))
        (fun i _ => Finset.sum_nonneg fun _ _ => flag_nonneg _) (Finset.mem_univ j))
      exact (flag_true hv).symm.le.trans (Finset.single_le_sum
        (f := fun u => flag (p.bodyHeavy j u (p.state R j.val))) (fun _ _ => flag_nonneg _)
          (Finset.mem_univ r))
    · rw [flag_false he]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => flag_nonneg _
  simp only [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : RoundIdx, ∑ _ : Fin 3, (stock.n:ℝ)*(1/2^68)) ?_ ?_
  · exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
      (p.bodyHeavy_bound hs j r _ j.isLt.le).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by norm_num))
  norm_num [stock, tfhepp]

end Trial
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
