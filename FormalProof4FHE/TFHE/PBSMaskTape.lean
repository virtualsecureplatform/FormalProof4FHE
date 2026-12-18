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

/-- Before the first nonzero update the accumulator stays initial.
The index of that first update is fixed by the address and the LUT. -/
def started (k : ℕ) : Prop :=
  ∃ i : RoundIdx, i.val < k ∧ Live p.addr i (firstAcc p.lut p.addr)

theorem before (R : RingTape) (k : ℕ) (hk : k ≤ stock.n) (hn : ¬p.started k) :
    p.state R k = firstAcc p.lut p.addr := by
  induction k with
  | zero => exact p.state_zero _
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    have he := ih (by omega) (fun ⟨j,hj,h⟩ => hn ⟨j,by omega,h⟩)
    have hh : ¬ Live p.addr i (p.state R i.val) := by
      rw [show i.val = k from rfl,he]
      exact fun h => hn ⟨i, Nat.lt_succ_self _,h⟩
    rw [p.state_step R i, p.idle R i _ hh]
    exact he

def omittedAt (k : ℕ) (j : RoundIdx) (old : Stored) :=
  ¬ Fine p.addr j old ∧ angle p.addr j % 2048 ≠ 0 ∧ p.started k

abbrev omitted (j : RoundIdx) := p.omittedAt j.val j

theorem omitted_fresh (j i : RoundIdx) (old : Stored) (h : Live p.addr i old) :
    (𝔼 W, flag (p.omittedAt (i.val+1) j (p.step i old W))) ≤ 1/2^64 := by
  by_cases hr : angle p.addr j % 2048 = 0
  · have hz (u : Stored) : ¬ p.omittedAt (i.val+1) j u := fun h' => h'.2.1 hr
    simp only [flag_false (hz _), Fintype.expect_const]
    norm_num
  refine le_trans ?_ (advance_spreads p.t p.s p.x p.addr i j old h hr).flat
  apply Finset.expect_le_expect
  intro W _
  by_cases hu : p.omittedAt (i.val+1) j (p.step i old W)
  · rw [flag_true hu]
    exact (flag_true (no_fine hu.1)).ge
  · rw [flag_false hu]
    exact flag_nonneg _

theorem started_next (i : RoundIdx) (R : RingTape) :
    p.started (i.val+1) ↔ p.started i.val ∨ Live p.addr i (p.state R i.val) := by
  by_cases h : p.started i.val
  · obtain ⟨j,hj,hh⟩ := h
    exact iff_of_true ⟨j,by omega,hh⟩ (.inl ⟨j,hj,hh⟩)
  rw [p.before R _ i.isLt.le h, or_iff_right h]
  constructor
  · rintro ⟨j,hj,hl⟩
    have : j = i := Fin.ext (by
      by_contra he
      exact h ⟨j,by omega,hl⟩)
    exact this ▸ hl
  · exact fun hh => ⟨i,by omega,hh⟩

theorem omitted_step (j i : RoundIdx) (R : RingTape) :
    (𝔼 W, flag (p.omittedAt (i.val+1) j (p.state (Function.update R i W) (i.val+1)))) ≤
    flag (p.omittedAt i.val j (p.state R i.val)) + 1/2^64 := by
  simp only [state_resample]
  by_cases h : Live p.addr i (p.state R i.val)
  · exact le_add_of_nonneg_of_le (flag_nonneg _) (p.omitted_fresh _ _ _ h)
  simp only [p.idle R i _ h, Fintype.expect_const, omittedAt, p.started_next i R, or_iff_left h]
  exact le_add_of_nonneg_right (by norm_num)

theorem omitted_bound (j : RoundIdx) (k : ℕ) (hk : k ≤ stock.n) :
    (𝔼 R, flag (p.omittedAt k j (p.state R k))) ≤ k * (1/2^64) := by
  induction k with
  | zero =>
    have h (u) : ¬ p.omittedAt 0 j u := fun ⟨_,_,_,h,_⟩ => Nat.not_lt_zero _ h
    simp only [flag_false (h _), Fintype.expect_const, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    rw [refresh _ i]
    refine (Finset.expect_le_expect (fun R _ => p.omitted_step j i R)).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (ih (Nat.le_of_succ_le hk)) _

theorem any_omitted :
    (𝔼 R, flag (∃ j, p.omitted j (p.state R j.val))) ≤ 1/2^45 := by
  refine le_trans (b := 𝔼 R, ∑ j, flag (p.omitted j (p.state R j.val))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    by_cases h : ∃ j, p.omitted j (p.state R j.val)
    · rw [flag_true h]
      obtain ⟨j,hj⟩ := h
      exact (flag_true hj).symm.le.trans
        (Finset.single_le_sum (f := fun i : RoundIdx => flag (p.omitted i (p.state R i.val)))
          (fun i _ => flag_nonneg _) (Finset.mem_univ j))
    · rw [flag_false h]
      exact Finset.sum_nonneg fun _ _ => flag_nonneg _
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (stock.n:ℝ) * (1/2^64)) ?_).trans ?_
  · intro j _
    exact (p.omitted_bound j _ j.isLt.le).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by norm_num))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [stock,tfhepp]

structure Test (c : ℝ) (g : Stored → ℝ) : Prop where
  cost : 0 ≤ c
  start : g (firstAcc p.lut p.addr) ≤ 1
  fresh : ∀ i old, Fine p.addr i old →
    (𝔼 W, g (p.step i old W)) ≤ Real.exp c
  coarse : ∀ i old, Live p.addr i old →
    (𝔼 W, g (p.step i old W)) ≤ Real.exp (c + 1/2)

theorem test_exp (w : RoundIdx → Poly) (hw : ∀ i j, |w i j| ≤ 1) (k : RoundIdx) :
    p.Test (exponent (w k)) (fun old => Real.exp (p.valueAt w k old)) where
  cost := exponent_nonneg _
  start := by rw [value_initial, Real.exp_zero]
  fresh i old h := by
    by_cases hr : angle p.addr k % 2048 = 0
    · have hz (u : Stored) : p.valueAt w k u = 0 := p.value_zero w k (by
        rw [diff_trivial _ _ _ hr]; rfl)
      simp only [hz, Real.exp_zero, Fintype.expect_const]
      exact Real.one_le_exp (exponent_nonneg _)
    exact (advance_fine p.t p.s p.x p.addr i k old h hr).mgf (w k) (hw k)
  coarse i old h := by
    by_cases hr : angle p.addr k % 2048 = 0
    · have hz (u : Stored) : p.valueAt w k u = 0 := p.value_zero w k (by
        rw [diff_trivial _ _ _ hr]; rfl)
      simp only [hz, Real.exp_zero, Fintype.expect_const]
      exact Real.one_le_exp (add_nonneg (exponent_nonneg _) (by norm_num))
    exact (advance_spreads p.t p.s p.x p.addr i k old h hr).coarse (w k) (hw k)

def clean (R : RingTape) (k : ℕ) :=
  ∀ j : RoundIdx, j.val < k → ¬ p.omitted j (p.state R j.val)

theorem clean_step (R : RingTape) (i : RoundIdx) (W : Block) :
    p.clean (Function.update R i W) (i.val+1) ↔
      p.clean R i.val ∧ ¬ p.omitted i (p.state R i.val) := by
  constructor
  · intro h
    constructor
    · intro j hj
      rw [← p.state_update R i W hj.le]
      exact h j (Nat.lt_succ_of_lt hj)
    · rw [← p.state_update R i W le_rfl]
      exact h i (Nat.lt_succ_self _)
  · rintro ⟨h,hi⟩ j hj
    rw [p.state_update R i W (Nat.le_of_lt_succ hj)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|he
    · exact h j hlt
    · exact Fin.ext he ▸ hi

variable (w : RoundIdx → Poly)

def total (R : RingTape) (k : ℕ) :=
  ∑ j ∈ Finset.range k,
    if h : j < stock.n then p.valueAt w ⟨j,h⟩ (p.state R j) else 0

def budget (w : RoundIdx → Poly) (k : ℕ) :=
  ∑ j ∈ Finset.range k, if h : j < stock.n then exponent (w ⟨j,h⟩) else 0

def weight (R : RingTape) (k : ℕ) :=
  flag (p.clean R k) * Real.exp (p.total w R k)

theorem weight_nonneg (R : RingTape) (k : ℕ) : 0 ≤ p.weight w R k :=
  mul_nonneg (flag_nonneg _) (Real.exp_pos _).le

theorem total_resample (R : RingTape) (i : RoundIdx) (W : Block) :
    p.total w (Function.update R i W) (i.val+1) =
      p.total w R i.val + p.valueAt w i (p.state R i.val) := by
  rw [total, Finset.sum_range_succ, dite_eq_left i.isLt, state_update _ _ _ _ le_rfl]
  refine congrArg (· + p.valueAt w i (p.state R i.val)) ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [p.state_update R i W (Finset.mem_range.mp hj).le]

theorem resample (R : RingTape) (i : RoundIdx) (W : Block) :
    p.weight w (Function.update R i W) (i.val+1) =
      p.weight w R i.val * Real.exp (p.valueAt w i (p.state R i.val)) *
        flag (¬p.omitted i (p.state R i.val)) := by
  unfold weight
  rw [total_resample, Real.exp_add, clean_step]
  by_cases h : ¬p.omitted i (p.state R i.val)
  · rw [and_iff_left h, flag_true h, mul_one, mul_assoc]
  · rw [flag_false h, flag_false (fun h' => h h'.2), zero_mul, mul_zero]

/-- A zero angle is deterministic once the low switch is fixed.
It consumes no randomness and preserves the old test. -/
theorem trivial_step (R : RingTape) (i : RoundIdx) (hr : angle p.addr i % 2048 = 0)
    (g : Stored → ℝ) :
    (𝔼 W, p.weight w (Function.update R i W) (i.val+1) *
      g (p.state (Function.update R i W) (i.val+1))) =
    p.weight w R i.val * g (p.state R i.val) := by
  have hi : ¬Live p.addr i (p.state R i.val) := by
    rintro ⟨z,j,h⟩
    apply h
    rw [digits, diff_trivial _ _ _ hr]
    simp only [decompose, Pi.zero_apply]
    exact signedDigit_zero _ _ (by decide +kernel) _
  have hn : ¬p.omitted i (p.state R i.val) := fun h => h.2.1 hr
  have hv : p.valueAt w i (p.state R i.val) = 0 :=
    p.value_zero w i (by rw [diff_trivial _ _ _ hr]; rfl)
  simp only [resample, hv, flag_true hn, state_resample, p.idle R i _ hi, Real.exp_zero,
    mul_one, Fintype.expect_const]

open scoped Classical in
def fee (k : ℕ) : ℝ := if p.started k then 1/2 else 0

theorem fee_mono (k : ℕ) : p.fee k ≤ p.fee (k+1) := by
  have h : p.started k → p.started (k+1) := fun ⟨j,hj,h⟩ => ⟨j,by omega,h⟩
  unfold fee
  split_ifs <;> norm_num
  tauto

/-- Only the first live update incurs the coarse-grid surcharge. -/
theorem refresh_bound (R : RingTape) (i : RoundIdx) (hr : angle p.addr i % 2048 ≠ 0)
    {c : ℝ} {g : Stored → ℝ} (hg : p.Test c g) :
    (𝔼 W, p.weight w (Function.update R i W) (i.val+1) *
      g (p.state (Function.update R i W) (i.val+1))) ≤
    p.weight w R i.val * Real.exp (p.valueAt w i (p.state R i.val)) *
      Real.exp (c + (p.fee (i.val+1) - p.fee i.val)) := by
  simp only [resample, state_resample, ← Finset.mul_expect]
  rw [mul_assoc _ (flag _)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (p.weight_nonneg _ _ _) (Real.exp_pos _).le)
  have hc := le_add_of_nonneg_right (a := c) (sub_nonneg.mpr (p.fee_mono i.val))
  by_cases hs : p.started i.val
  · by_cases hf : Fine p.addr i (p.state R i.val)
    · rw [flag_true (show ¬p.omitted i (p.state R i.val) from fun ho => ho.1 hf), one_mul]
      exact (hg.fresh _ _ hf).trans (Real.exp_le_exp.mpr hc)
    rw [flag_false (not_not.mpr (show p.omitted i (p.state R i.val) from ⟨hf,hr,hs⟩)), zero_mul]
    exact (Real.exp_pos _).le
  rw [flag_true (show ¬p.omitted i (p.state R i.val) from fun ho => hs ho.2.2), one_mul]
  by_cases h : Live p.addr i (p.state R i.val)
  · have hn := (p.started_next i R).mpr (.inr h)
    rw [fee, fee, ite_eq_left hn, ite_eq_right hs, sub_zero]
    exact hg.coarse _ _ h
  simp only [p.idle R i _ h, Fintype.expect_const]
  rw [p.before R _ i.isLt.le hs]
  exact hg.start.trans (Real.one_le_exp (hg.cost.trans hc))

theorem mgf (hw : ∀ i j, |w i j| ≤ 1) (k : ℕ) (hk : k ≤ stock.n)
    {c : ℝ} {g : Stored → ℝ} (hg : p.Test c g) :
    (𝔼 R, p.weight w R k * g (p.state R k)) ≤ Real.exp (budget w k + c + p.fee k) := by
  induction k generalizing c g with
  | zero =>
    have hc (R : RingTape) : p.clean R 0 := fun _ hj => by omega
    have hf : p.fee 0 = 0 := by simp [fee, started]
    simp only [weight, flag_true (hc _), total, budget, Finset.range_zero, Finset.sum_empty,
      Real.exp_zero, one_mul, state_zero, Fintype.expect_const, zero_add, hf, add_zero]
    exact hg.start.trans (Real.one_le_exp hg.cost)
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    have hq : budget w (k+1) = budget w k + exponent (w i) := by
      rw [budget, Finset.sum_range_succ, dite_eq_left (show k < stock.n from hk)]
      rfl
    rw [hq, refresh _ i]
    by_cases hr : angle p.addr i % 2048 = 0
    · refine (Finset.expect_le_expect (fun R _ => (p.trivial_step w R i hr g).le)).trans ?_
      refine (ih (Nat.le_of_succ_le hk) hg).trans (Real.exp_le_exp.mpr ?_)
      linarith [exponent_nonneg (w i), p.fee_mono k]
    refine (Finset.expect_le_expect (fun R _ => p.refresh_bound w R i hr hg)).trans ?_
    rw [← Finset.expect_mul]
    have hnext := ih (Nat.le_of_succ_le hk) (p.test_exp w hw i)
    refine (mul_le_mul_of_nonneg_right hnext (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by simp only [i]; ring_nf; exact le_rfl))

def actual (R : RingTape) := ∑ i, p.valueAt w i (p.state R i.val)

theorem total_mgf (hw : ∀ i j, |w i j| ≤ 1) :
    (𝔼 R, flag (p.clean R stock.n) * Real.exp (p.actual w R)) ≤
      Real.exp ((∑ i, exponent (w i)) + 1/2) := by
  have hg : p.Test 0 (fun _ => 1) :=
    ⟨le_rfl, le_rfl, fun _ _ _ => by rw [Fintype.expect_const, Real.exp_zero],
     fun _ _ _ => by rw [Fintype.expect_const]; exact Real.one_le_exp (by norm_num)⟩
  have h := p.mgf w hw _ le_rfl hg
  have hf : p.fee stock.n ≤ 1/2 := by unfold fee; split <;> norm_num
  replace h := h.trans (Real.exp_le_exp.mpr (add_le_add_right hf _))
  simpa only [weight, total, actual, budget, mul_one, add_zero,
    ← Fin.sum_univ_eq_sum_range, Fin.isLt, dite_eq_left] using h

/-- Spend 2⁻⁴⁵ on the signed exponential tail and another 2⁻⁴⁵ on
discarded paths. No independence between these events is used. -/
theorem one_side (hw : ∀ i j, |w i j| ≤ 1) {b : ℝ} (hb : (∑ i, exponent (w i)) + 32 ≤ b) :
    (𝔼 R, flag (b ≤ p.actual w R)) ≤ 1/2^44 := by
  have ht : (𝔼 R, flag (p.clean R stock.n ∧ b ≤ p.actual w R)) ≤ 1/2^45 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos b)
    rw [Finset.mul_expect]
    refine le_trans ?_ ((p.total_mgf w hw).trans ?_)
    · apply Finset.expect_le_expect
      intro R _
      by_cases h : p.clean R stock.n ∧ b ≤ p.actual w R
      · rw [flag_true h, flag_true h.1, one_mul, mul_one]
        exact Real.exp_le_exp.mpr h.2
      · rw [flag_false h, mul_zero]
        exact mul_nonneg (flag_nonneg _) (Real.exp_pos _).le
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have hh : (∑ i, exponent (w i)) + 1/2 + (45:ℕ) * Real.log 2 ≤ b := by
      push_cast
      linarith [Real.log_two_lt_d9]
    simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      using Real.exp_le_exp.mpr hh
  refine le_trans (b := 𝔼 R, (flag (p.clean R stock.n ∧ b ≤ p.actual w R) +
    flag (∃ j, p.omitted j (p.state R j.val)))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    apply flag_union
    intro h
    exact or_iff_not_imp_right.mpr fun hn => ⟨fun j _ hj => hn ⟨j,hj⟩, h⟩
  rw [Finset.expect_add_distrib]
  exact (add_le_add ht p.any_omitted).trans (by norm_num)

theorem two_sides (hw : ∀ i j, |w i j| ≤ 1) {b : ℝ} (hb : (∑ i, exponent (w i)) + 32 ≤ b) :
    (𝔼 R, flag (b ≤ |p.actual w R|)) ≤ 1/2^43 := by
  have hn (i j) : |(-w) i j| ≤ 1 := by simpa using hw i j
  have hb' : (∑ i, exponent ((-w) i)) + 32 ≤ b := by simpa [exponent] using hb
  have he (R : RingTape) : p.actual (-w) R = -p.actual w R := by
    simp only [actual, valueAt, Pi.neg_apply, score, Int.cast_neg, neg_mul, neg_div,
      Finset.sum_neg_distrib]
  refine le_trans (b := 𝔼 R, (flag (b ≤ p.actual w R) +
    flag (b ≤ p.actual (-w) R))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    rw [he]
    exact flag_union (by rw [abs_eq_max_neg, le_max_iff]; exact id)
  rw [Finset.expect_add_distrib]
  exact (add_le_add (p.one_side w hw hb) (p.one_side _ hn hb')).trans (by norm_num)

end Trial
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
