module

public import FormalProof4FHE.TFHE.PBSMaskProjection

@[expose] public section

/-! Row energy from translations of one fresh mask block. The shift
moves the selected six-bit digit through a full period. Numerical error
can move it across one boundary, including the signed wrap. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
open Words Words.Fourier Words.Fourier.Stockham Projected
open scoped Fin.CommRing BigOperators

noncomputable section
namespace Energy
abbrev Bin := Fin 64

def envelope (k : Bin) := min 32 (((k.val : ℤ)-32).natAbs + 1)
def cost (k : Bin) := ((envelope k:ℝ)^2)/1024

def bin (x : ℤ) (r : Fin 3) : Equiv.Perm Bin :=
  Equiv.addLeft (((signedDigit 6 3 x r + 32) : ℤ) : Bin)

theorem moved (x v δ : ℤ) (r : Fin 3) (y : Bin) (hd : |δ| ≤ 34)
    (hv : v ≡ x + 128 * (128 * (64:ℤ)^r.val * y.val) + δ [ZMOD 2^32]) :
    (signedDigit 6 3 v r).natAbs ≤ envelope (bin x r y) := by
  have hb : ((bin x r y).val:ℤ) = (signedDigit 6 3 x r + 32 + y.val) % 64 := by
    change (((((signedDigit 6 3 x r + 32 : ℤ) : Bin) + y).val : ℕ) : ℤ) = _
    rw [Fin.val_add, Fin.val_intCast, Int.natCast_emod, Int.natCast_add,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    norm_num [Int.add_emod]
  unfold envelope
  rw [abs_le] at hd
  fin_cases r <;> norm_num [Int.ModEq, signedDigit, digit, halfStep, offset] at hv hb ⊢ <;> omega

def cubic (k : Bin) : ℕ :=
  let u := (envelope k)^2
  9*1024^3 + 9*1024^2*u + 4608*u^2 + 2*u^3

theorem exponential (k : Bin) : Real.exp (cost k) ≤ cubic k / (9*1024^3:ℝ) := by
  have hx : 0 ≤ cost k := by unfold cost; positivity
  have h : |cost k| ≤ 1 := by
    rw [abs_of_nonneg hx,cost]
    have he : (envelope k:ℝ) ≤ 32 := by exact_mod_cast min_le_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (envelope k)]
  have ht := (abs_le.mp (Real.exp_bound h (show (0:ℕ) < 3 by decide))).2
  rw [abs_of_nonneg hx] at ht
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  unfold cubic
  dsimp only
  push_cast
  unfold cost at *
  linarith

theorem average : (𝔼 k, Real.exp (cost k)) ≤ Real.exp (433/1000) := by
  have h : (∑ k, cubic k) * 100 ≤ 154 * 64 * (9*1024^3) := by
    rw [← List.sum_ofFn]
    decide +kernel
  refine (Finset.expect_le_expect (fun k _ => exponential k)).trans ?_
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, ← Nat.cast_sum, Fintype.card_fin]
  have hc : ((∑ k, cubic k : ℕ):ℝ) * 100 ≤ 154*64*(9*1024^3) := by exact_mod_cast h
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 433/1000 by norm_num) 5)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  push_cast at hc
  linarith

def row (r : Fin 3) (v : Poly) : ℝ := ∑ i, (signedDigit 6 3 (v i) r:ℝ)^2

theorem row_tail256 {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f 256) (r : Fin 3) :
    (𝔼 a, flag (512000 < row r (f a))) ≤ 1/2^78 := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun y : Index → Bin => hg (fun i => 64 * (64:ℤ)^r.val * (y i).val)
  apply perm_bound _ e
  intro a
  let b := fun i y => cost (bin (g a i) r y)
  have hm (i) : (𝔼 y, Real.exp (b i y)) ≤ Real.exp (433/1000) :=
    (Fintype.expect_equiv (bin (g a i) r) _ (fun k => Real.exp (cost k)) (fun _ => rfl)).le.trans average
  refine exp_tail _ (exp_product b hm) (b := 500) ?_ ?_
  · intro y hy
    have hh : row r (f (e y a)) / 1024 ≤ ∑ i, b i (y i) := by
      rw [row, Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨δ,hd,hv⟩ := he y a i
      rw [show 256 * (64 * (64:ℤ)^r.val * (y i).val) = 128 * (128 * (64:ℤ)^r.val * (y i).val) by ring] at hv
      have hs : |(signedDigit 6 3 (f (e y a) i) r:ℝ)| ≤ (envelope (bin (g a i) r (y i)):ℝ) := by
        exact_mod_cast (show |signedDigit 6 3 (f (e y a) i) r| ≤
            (envelope (bin (g a i) r (y i)):ℤ) from by
              rw [← Int.natCast_natAbs]; exact_mod_cast moved _ _ _ _ _ hd hv)
      exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hs.trans (le_abs_self _))) (by norm_num)
    exact le_trans (by linarith) hh
  · norm_num [Index]
    linarith [Real.log_two_lt_d9]

theorem row_tail {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f) (r : Fin 3) :
    (𝔼 a, flag (512000 < row r (f a))) ≤ 1/2^78 := by
  apply row_tail256 _ r
  obtain ⟨g,hg⟩ := h
  refine ⟨g, fun z => ?_⟩
  obtain ⟨e,he⟩ := hg (fun i => 2*z i)
  refine ⟨e, fun a i => ?_⟩
  simpa only [← mul_assoc, show (128:ℤ)*2 = 256 by decide] using he a i
end Energy

def energyBad (s : Setup stock) (t : Twiddles) (center : ℤ) (lut : LUT) (x : Errors stock) :=
  ∃ i r, 512000 < Energy.row r (s.diff (backend t s) center x lut i false)

namespace Trial
variable (p : Trial)

def heavy (j : RoundIdx) (r : Fin 3) (old : Stored) :=
  512000 < Energy.row r (difference p.addr j old false)

theorem light_zero (j : RoundIdx) (r : Fin 3) (old : Stored)
    (h : difference p.addr j old false = 0) : ¬p.heavy j r old := by
  have hz : signedDigit 6 3 0 r = 0 := signedDigit_zero _ _ (by decide) _
  simp [heavy, Energy.row, h, hz]

theorem heavy_step (j : RoundIdx) (r : Fin 3) (i : RoundIdx) (R : RingTape) :
    (𝔼 W, flag (p.heavy j r (p.state (Function.update R i W) (i.val+1)))) ≤
      flag (p.heavy j r (p.state R i.val)) + 1/2^78 := by
  simp only [state_resample]
  by_cases h : Live p.addr i (p.state R i.val)
  · by_cases hr : angle p.addr j % 2048 = 0
    · have he (u) : ¬p.heavy j r u := p.light_zero j r u (by rw [diff_trivial _ _ _ hr]; rfl)
      simp only [flag_false (he _), Fintype.expect_const]
      norm_num
    exact le_add_of_nonneg_of_le (flag_nonneg _) (Energy.row_tail
      (advance_spreads p.t p.s p.x p.addr i j _ h hr) r)
  simp only [p.idle R i _ h, Fintype.expect_const]
  exact le_add_of_nonneg_right (by norm_num)

theorem heavy_bound (j : RoundIdx) (r : Fin 3) (k : ℕ) (hk : k ≤ stock.n) :
    (𝔼 R, flag (p.heavy j r (p.state R k))) ≤ k * (1/2^78) := by
  induction k with
  | zero =>
    have hm : firstAcc p.lut p.addr false = 0 := by
      funext j
      simp [firstAcc, store, shift, extend, table]
    have h := p.light_zero j r (firstAcc p.lut p.addr) (by
      funext i; rw [diff_eq, hm, map_zero]; simp)
    simp only [state_zero, flag_false h, Fintype.expect_const, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    rw [refresh _ i]
    refine (Finset.expect_le_expect (fun R _ => p.heavy_step j r i R)).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (ih (Nat.le_of_succ_le hk)) _

theorem mask_energy45 :
    (𝔼 R, flag (energyBad (withRing p.s R) p.t p.center p.lut p.x)) ≤ 1/2^55 := by
  refine le_trans (b := 𝔼 R, ∑ j, ∑ r, flag (p.heavy j r (p.state R j.val))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    by_cases he : energyBad (withRing p.s R) p.t p.center p.lut p.x
    · rw [flag_true he]
      obtain ⟨j,r,h⟩ := he
      have hv : p.heavy j r (p.state R j.val) := h
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => ∑ u, flag (p.heavy i u (p.state R i.val)))
        (fun i _ => Finset.sum_nonneg fun _ _ => flag_nonneg _) (Finset.mem_univ j))
      exact (flag_true hv).symm.le.trans (Finset.single_le_sum
        (f := fun u => flag (p.heavy j u (p.state R j.val))) (fun _ _ => flag_nonneg _)
          (Finset.mem_univ r))
    · rw [flag_false he]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => flag_nonneg _
  simp only [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : RoundIdx, ∑ _ : Fin 3, (stock.n:ℝ)*(1/2^78)) ?_ ?_
  · exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
      (p.heavy_bound j r _ j.isLt.le).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by norm_num))
  norm_num [stock, tfhepp]

theorem energy_tail :
    (𝔼 R, flag (energyBad (withRing p.s R) p.t p.center p.lut p.x)) ≤ 1/2^44 :=
  p.mask_energy45.trans (by norm_num)
end Trial
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
