module

public import FormalProof4FHE.TFHE.PBSFreshBlock

@[expose] public section

/-! Sequential resampling for blind rotation. The addresses, secrets,
switching masks, polynomial and error words are fixed. At step i the
current accumulator is independent of the fresh block at index i. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

structure Trial where
  t : Twiddles
  s : Setup stock
  center : ℤ
  x : Errors stock
  lut : LUT

namespace Trial

variable (p : Trial)

def addr := p.s.address p.center p.x

def state (R : RingTape) :=
  (withRing p.s R).acc (backend p.t (withRing p.s R)) p.center p.x p.lut

def step (i : RoundIdx) := advance p.t p.s p.x p.addr i

theorem state_zero (R : RingTape) : p.state R 0 = firstAcc p.lut p.addr := by
  rw [state, Setup.acc, states]
  rfl

theorem state_step (R : RingTape) (i : RoundIdx) :
    p.state R (i.val+1) = p.step i (p.state R i.val) (R i) := by
  rw [state, Setup.acc_step]
  rfl

theorem state_update (R : RingTape) (i : RoundIdx) (W : Block) {k : ℕ} (hk : k ≤ i.val) :
    p.state (Function.update R i W) k = p.state R k := by
  induction k with
  | zero => rw [state_zero, state_zero]
  | succ k ih =>
    let j : RoundIdx := ⟨k, lt_of_lt_of_le hk (le_of_lt i.isLt)⟩
    have hj : j ≠ i := Fin.ne_of_val_ne (ne_of_lt hk)
    rw [p.state_step _ j, p.state_step _ j, Function.update_of_ne hj, ih (by omega : k ≤ i.val)]

theorem state_word (R : RingTape) (i : RoundIdx) (b : Bool) (j : Index) :
    p.state R i.val b j % 2^32 = p.state R i.val b j := by
  rcases i with ⟨_|k,h⟩
  · rw [Fin.val_mk, state_zero, firstAcc, store, Int.emod_emod]
  · rw [Fin.val_mk, p.state_step R ⟨k,by omega⟩, step, advance, cmuxStep, store, Int.emod_emod]

theorem state_resample (R : RingTape) (i : RoundIdx) (W : Block) :
    p.state (Function.update R i W) (i.val+1) = p.step i (p.state R i.val) W := by
  rw [state_step, state_update _ _ _ _ le_rfl, Function.update_self]

theorem idle (R : RingTape) (i : RoundIdx) (W : Block)
    (h : ¬ Live p.addr i (p.state R i.val)) : p.step i (p.state R i.val) W = p.state R i.val := by
  rw [step, advance_idle _ _ _ _ _ _ _ h]
  exact funext fun b => funext fun j => p.state_word R i b j

def valueAt (w : RoundIdx → Poly) (k : RoundIdx) (old : Stored) :=
  score (w k) (difference p.addr k old false)

theorem value_zero (w : RoundIdx → Poly) (k : RoundIdx) {old : Stored}
    (h : difference p.addr k old false = 0) : p.valueAt w k old = 0 := by
  rw [valueAt, h]
  norm_num [score, roundingError, halfStep]

theorem value_initial (w : RoundIdx → Poly) (k : RoundIdx) :
    p.valueAt w k (firstAcc p.lut p.addr) = 0 := by
  apply p.value_zero
  have hm : firstAcc p.lut p.addr false = 0 := by
    funext j
    simp [firstAcc, store, shift, extend, table]
  funext j
  rw [diff_eq, hm, map_zero]
  simp

structure Test (g : Stored → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ g u
  start : g (firstAcc p.lut p.addr) ≤ 1
  fresh : ∀ i old, Live p.addr i old →
    (𝔼 W, g (p.step i old W)) ≤ Real.exp (3/2)

theorem test_exp (w : RoundIdx → Poly) (hw : ∀ i j, |w i j| ≤ 1) (k : RoundIdx) :
    p.Test (fun old => Real.exp (p.valueAt w k old)) where
  nonneg _ := (Real.exp_pos _).le
  start := by rw [value_initial, Real.exp_zero]
  fresh i old h := by
    by_cases hr : angle p.addr k % 2048 = 0
    · have hz (u : Stored) : p.valueAt w k u = 0 := p.value_zero w k (by
        rw [diff_trivial _ _ _ hr]; rfl)
      simp only [hz, Real.exp_zero, Fintype.expect_const]
      exact Real.one_le_exp (by norm_num)
    exact (advance_spreads p.t p.s p.x p.addr i k old h hr).mgf (w k) (hw k)

variable (w : RoundIdx → Poly)

/-- Only add a score when some digit has survived decomposition.
An omitted nonzero score will be charged separately. -/
def increment (i : RoundIdx) (old : Stored) : ℝ := by
  classical
  exact if Live p.addr i old then p.valueAt w i old else (0:ℝ)

def total (R : RingTape) (k : ℕ) :=
  ∑ j ∈ Finset.range k,
    if h : j < stock.n then p.increment w ⟨j,h⟩ (p.state R j) else 0

theorem total_step (R : RingTape) (i : RoundIdx) :
    p.total w R (i.val+1) = p.total w R i.val + p.increment w i (p.state R i.val) := by
  rw [total, Finset.sum_range_succ, dite_eq_left i.isLt]
  rfl

theorem total_update (R : RingTape) (i : RoundIdx) (W : Block) :
    p.total w (Function.update R i W) i.val = p.total w R i.val := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [p.state_update R i W (Finset.mem_range.mp hj).le]

theorem total_resample (R : RingTape) (i : RoundIdx) (W : Block) :
    p.total w (Function.update R i W) (i.val+1) =
      p.total w R i.val + p.increment w i (p.state R i.val) := by
  rw [total_step, total_update, state_update _ _ _ _ le_rfl]

/-- Average only the next block. Keep the two possibilities separate:
the fresh branch consumes the current test, and an idle branch keeps
the old test and makes no contribution to the truncated sum. -/
theorem refresh_bound (R : RingTape) (i : RoundIdx) {g : Stored → ℝ} (hg : p.Test g) :
    (𝔼 W, Real.exp (p.total w (Function.update R i W) (i.val+1)) *
      g (p.state (Function.update R i W) (i.val+1))) ≤
    Real.exp (3/2) * (Real.exp (p.total w R i.val) *
      Real.exp (p.valueAt w i (p.state R i.val))) +
    Real.exp (p.total w R i.val) * g (p.state R i.val) := by
  simp only [total_resample, state_resample, ← Finset.mul_expect, Real.exp_add]
  by_cases h : Live p.addr i (p.state R i.val)
  · rw [increment, ite_eq_left h]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (Real.exp_pos _).le (hg.nonneg _))
    rw [mul_comm (Real.exp (3/2))]
    exact mul_le_mul_of_nonneg_left (hg.fresh _ _ h) (by positivity)
  · simp only [p.idle R i _ h, Fintype.expect_const, increment, ite_eq_right h,
      Real.exp_zero, mul_one]
    exact le_add_of_nonneg_left (by positivity)

private theorem cost (v : ℝ) :
    Real.exp (3/2) * Real.exp v + Real.exp v ≤ Real.exp (v+5/2) := by
  have h : Real.exp (3/2) + 1 ≤ Real.exp (5/2) := by
    rw [show (5:ℝ)/2 = 3/2 + 1 by norm_num, Real.exp_add]
    have h1 := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 3/2)
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (3/2)).le
    linarith
  rw [Real.exp_add, mul_comm (Real.exp v)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (Real.exp_pos v).le

/-- Simultaneously control the partial sum with *any* next test, even
after arbitrarily many consecutive idle rounds. -/
theorem mgf (hw : ∀ i j, |w i j| ≤ 1) (k : ℕ) (hk : k ≤ stock.n)
    {g : Stored → ℝ} (hg : p.Test g) :
    (𝔼 R, Real.exp (p.total w R k) * g (p.state R k)) ≤ Real.exp (k * (5/2)) := by
  induction k generalizing g with
  | zero =>
    simpa only [total, Finset.range_zero, Finset.sum_empty, Real.exp_zero, one_mul,
      state_zero, Fintype.expect_const, Nat.cast_zero, zero_mul] using hg.start
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    rw [refresh _ i]
    refine (Finset.expect_le_expect (fun R _ => p.refresh_bound w R i hg)).trans ?_
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have h₁ := ih (Nat.le_of_succ_le hk) (p.test_exp w hw i)
    have h₂ := ih (Nat.le_of_succ_le hk) hg
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (3/2)).le) h₂).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    exact cost _

theorem total_mgf (hw : ∀ i j, |w i j| ≤ 1) :
    (𝔼 R, Real.exp (p.total w R stock.n)) ≤ Real.exp 1575 := by
  have hg : p.Test (fun _ => 1) :=
    ⟨fun _ => zero_le_one, le_rfl, fun _ _ _ => by
      rw [Fintype.expect_const]
      exact Real.one_le_exp (by norm_num)⟩
  have h := p.mgf w hw _ le_rfl hg
  simpa only [mul_one, show (stock.n:ℝ) * (5/2) = 1575 by norm_num [stock,tfhepp]] using h

/-- Idle rounds with a nonzero mask score must be accounted for.
A state reached by several idle steps is equal to the last fresh
output or the initial trivial mask. -/
def omitted (j : RoundIdx) (old : Stored) :=
  ¬ Live p.addr j old ∧ p.valueAt w j old ≠ 0

theorem omitted_fresh (j i : RoundIdx) (old : Stored) (h : Live p.addr i old) :
    (𝔼 W, flag (p.omitted w j (p.step i old W))) ≤ 1/2^64 := by
  by_cases hr : angle p.addr j % 2048 = 0
  · have hz (u : Stored) : ¬ p.omitted w j u := fun h' => h'.2
      (p.value_zero w j (by rw [diff_trivial _ _ _ hr]; rfl))
    simp only [flag_false (hz _), Fintype.expect_const]
    norm_num
  refine le_trans ?_ (advance_spreads p.t p.s p.x p.addr i j old h hr).near
  apply Finset.expect_le_expect
  intro W _
  by_cases hu : p.omitted w j (p.step i old W)
  · rw [flag_true hu]
    exact (flag_true (zero_near _ _ _ hu.1)).ge
  · rw [flag_false hu]
    exact flag_nonneg _

theorem omitted_step (j i : RoundIdx) (R : RingTape) :
    (𝔼 W, flag (p.omitted w j (p.state (Function.update R i W) (i.val+1)))) ≤
    flag (p.omitted w j (p.state R i.val)) + 1/2^64 := by
  simp only [state_resample]
  by_cases h : Live p.addr i (p.state R i.val)
  · exact le_add_of_nonneg_of_le (flag_nonneg _) (p.omitted_fresh w _ _ _ h)
  simp only [p.idle R i _ h, Fintype.expect_const]
  exact le_add_of_nonneg_right (by norm_num)

theorem omitted_bound (j : RoundIdx) (k : ℕ) (hk : k ≤ stock.n) :
    (𝔼 R, flag (p.omitted w j (p.state R k))) ≤ k * (1/2^64) := by
  induction k with
  | zero =>
    have h : ¬ p.omitted w j (firstAcc p.lut p.addr) := fun hu => hu.2 (p.value_initial w j)
    simp only [state_zero, flag_false h, Fintype.expect_const, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    rw [refresh _ i]
    refine (Finset.expect_le_expect (fun R _ => p.omitted_step w j i R)).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (ih (Nat.le_of_succ_le hk)) _

def actual (R : RingTape) := ∑ i, p.valueAt w i (p.state R i.val)

theorem actual_eq (R : RingTape)
    (h : ¬∃ j, p.omitted w j (p.state R j.val)) :
    p.actual w R = p.total w R stock.n := by
  rw [actual, total, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [dite_eq_left j.isLt, increment]
  split
  · rfl
  next hn => exact not_ne_iff.mp fun hv => h ⟨j,hn,hv⟩

theorem any_omitted :
    (𝔼 R, flag (∃ j, p.omitted w j (p.state R j.val))) ≤ 1/2^44 := by
  refine le_trans (b := 𝔼 R, ∑ j, flag (p.omitted w j (p.state R j.val))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    by_cases h : ∃ j, p.omitted w j (p.state R j.val)
    · rw [flag_true h]
      obtain ⟨j,hj⟩ := h
      exact (flag_true hj).symm.le.trans
        (Finset.single_le_sum (f := fun i : RoundIdx => flag (p.omitted w i (p.state R i.val)))
          (fun i _ => flag_nonneg _) (Finset.mem_univ j))
    · rw [flag_false h]
      exact Finset.sum_nonneg fun _ _ => flag_nonneg _
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (stock.n:ℝ) * (1/2^64)) ?_).trans ?_
  · intro j _
    exact (p.omitted_bound w j _ j.isLt.le).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by norm_num))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [stock,tfhepp]

/-- 630 * 5/2 = 1575 and 1575 + 44 log 2 < 1610.
A second 2⁻⁴⁴ covers all omitted contributions. -/
theorem one_side (hw : ∀ i j, |w i j| ≤ 1) :
    (𝔼 R, flag (1610 ≤ p.actual w R)) ≤ 1/2^43 := by
  have ht : (𝔼 R, flag (1610 ≤ p.total w R stock.n)) ≤ 1/2^44 :=
    exp_tail _ (b := 1610) (p.total_mgf w hw) (fun _ h => h)
      (by push_cast; linarith [Real.log_two_lt_d9])
  refine le_trans (b := 𝔼 R, (flag (1610 ≤ p.total w R stock.n) +
    flag (∃ j, p.omitted w j (p.state R j.val)))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    apply flag_union
    intro h
    exact or_iff_not_imp_right.mpr fun hn => (p.actual_eq w R hn) ▸ h
  rw [Finset.expect_add_distrib]
  exact (add_le_add ht (p.any_omitted w)).trans (by norm_num)

theorem two_sides (hw : ∀ i j, |w i j| ≤ 1) :
    (𝔼 R, flag (1610 ≤ |p.actual w R|)) ≤ 1/2^42 := by
  have hn (i j) : |(-w) i j| ≤ 1 := by simpa using hw i j
  have he (R : RingTape) : p.actual (-w) R = -p.actual w R := by
    simp only [actual, valueAt, Pi.neg_apply, score, Int.cast_neg, neg_mul, neg_div,
      Finset.sum_neg_distrib]
  refine le_trans (b := 𝔼 R, (flag (1610 ≤ p.actual w R) +
    flag (1610 ≤ p.actual (-w) R))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    rw [he]
    exact flag_union (by rw [abs_eq_max_neg, le_max_iff]; exact id)
  rw [Finset.expect_add_distrib]
  exact (add_le_add (p.one_side w hw) (p.one_side _ hn)).trans (by norm_num)

end Trial

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
