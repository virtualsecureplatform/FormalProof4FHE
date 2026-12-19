module
public import FormalProof4FHE.TFHE.PBSTightGates
@[expose] public section

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

def z (b : Bool) (j : Fin 32) : ℤ :=
  if b then roundingError j.val 5 else -roundingError j.val 5

def cost (b : Bool) (j : Fin 32) := (z b j : ℝ)/32

private theorem small {x : ℝ} (h : |x| ≤ 1/2) :
    Real.exp x ≤ 1 + x + 5/8*x^2 := by
  have ht := (abs_le.mp (Real.exp_bound (h.trans (by norm_num))
    (show (0:ℕ) < 3 by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have hr := mul_le_mul_of_nonneg_left h (sq_nonneg |x|)
  rw [pow_succ |x| 2, sq_abs] at ht
  rw [sq_abs] at hr
  linarith [sq_nonneg x]

def major (b : Bool) (j : Fin 32) : ℤ := 8192 + 256*z b j + 5*(z b j)^2

theorem mgf (b : Bool) : (𝔼 j, Real.exp (cost b j)) ≤ Real.exp (7/100) := by
  have hm (j : Fin 32) : Real.exp (cost b j) ≤ (major b j:ℝ)/8192 := by
    have h : |z b j| ≤ 16 := by
      unfold z
      split <;> norm_num [roundingError, halfStep, abs_le] <;> omega
    have hr : |(z b j:ℝ)| ≤ 16 := by exact_mod_cast h
    refine (small (x := cost b j) (by rw [cost,abs_div]; norm_num; linarith)).trans ?_
    unfold cost major
    push_cast
    exact le_of_eq (by ring)
  have h : (∑ j, major b j) ≤ 280494 := by
    rw [← List.sum_ofFn]
    cases b <;> decide +kernel
  have hr : ((∑ j, major b j : ℤ):ℝ) ≤ 280494 := by exact_mod_cast h
  refine (Finset.expect_le_expect (fun j _ => hm j)).trans ?_
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, ← Int.cast_sum, Fintype.card_fin]
  refine le_trans ?_ (Real.add_one_le_exp _)
  norm_num only [Nat.cast_ofNat]
  linarith

def signedSum (k : RoundIdx → Bool) (v : RoundIdx → Fin 32) := ∑ i, cost (k i) (v i)

theorem side (k : RoundIdx → Bool) :
    (𝔼 v, flag (77 ≤ signedSum k v)) ≤ 1/2^45 := by
  refine exp_tail (signedSum k) (b := 77)
    (exp_product (fun i => cost (k i)) (fun i => mgf _)) (fun _ h => h) ?_
  rw [Fintype.card_fin, show stock.n = 630 by rfl]
  push_cast
  linarith [Real.log_two_lt_d9]

def pass (s : Setup stock) := |signedSum s.key (lowField s)| < 77

theorem field_eq (s : Setup stock) (i : RoundIdx) :
    roundingError (lowField s i).val 5 = (s.address 0 0).res i := by
  unfold lowField AddressData.res
  rw [show stock.lowBits - 11 = 5 by decide +kernel]
  generalize (s.address 0 0).mask i = x
  norm_num [Fin.val_intCast, roundingError, halfStep]
  omega

theorem terms (s : Setup stock) (h : pass s) :
    |∑ i, (s.address 0 0).term i| ≤ 1232/65536 := by
  have he : signedSum s.key (lowField s) = (∑ i, (s.address 0 0).term i)*4096 := by
    rw [signedSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [cost, z, field_eq, AddressData.term, show stock.lowBits = 16 by rfl,
      show (s.address 0 0).key = s.key by rfl]
    cases s.key i <;> norm_num <;> ring
  unfold pass at h
  rw [he, abs_mul] at h
  norm_num at h
  linarith

variable (g : Gate) (s : Setup stock) (y : Gate.Mask stock)
theorem signed_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (m : MaskSource μ) :
    μ.real {ω | ¬ pass (drawSetup g s y (m.draw ω))} ≤ 1/2^44 := by
  rw [m.joint.measureReal_eq (p := fun a => ¬ pass (drawSetup g s y a))
    ((Set.to_countable _).measurableSet), uniform_mean, mean g s y (fun u => flag (¬pass u))]
  have hr (a : Prefix) (R : RingTape) :
      pass (withRing (combined g s y a) R) = pass (combined g s y a) := rfl
  simp only [hr, Fintype.expect_const]
  change (𝔼 a, flag (¬ |signedSum s.key (lowField (combined g s y a))| < 77)) ≤ _
  rw [low_uniform g s y (fun v => flag (¬ |signedSum s.key v| < 77))] -- key unchanged
  refine le_trans (b := 𝔼 v, (flag (77 ≤ signedSum s.key v) +
    flag (77 ≤ signedSum (fun i => !(s.key i)) v))) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    have hn : signedSum (fun i => !(s.key i)) v = -signedSum s.key v := by
      rw [signedSum, signedSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases s.key i <;> simp [cost,z] <;> ring
    rw [hn]
    by_cases h : ¬ |signedSum s.key v| < 77
    · rw [flag_true h]
      rcases le_abs.mp (le_of_not_gt h) with h|h
      · exact (flag_true h).symm.le.trans (le_add_of_nonneg_right (flag_nonneg _))
      · exact (flag_true h).symm.le.trans (le_add_of_nonneg_left (flag_nonneg _))
    · rw [flag_false h]
      exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  · rw [Finset.expect_add_distrib]
    exact (add_le_add (side _) (side _)).trans (by norm_num)
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
