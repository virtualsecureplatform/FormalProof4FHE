module
public import FormalProof4FHE.TFHE.PBSAdaptiveKS
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
theorem mid_side (k : RoundIdx → Bool) :
    (𝔼 v, flag (51 ≤ signedSum k v)) ≤ 1/2^19 := by
  refine exp_tail (signedSum k) (b := 51)
    (exp_product (fun i => cost (k i)) (fun i => Wide.mgf _)) (fun _ h => h) ?_
  rw [Fintype.card_fin, show stock.n = 630 by rfl]
  push_cast
  linarith [Real.log_two_lt_d9]
variable (s : Setup stock)
theorem mid_mean :
    (𝔼 v, flag (¬ |signedSum s.key (fields v)| < 51)) ≤ 1/2^18 := by
  rw [reduce_mean (fun y => flag (¬ |signedSum s.key y| < 51))]
  refine le_trans (b := 𝔼 v, (flag (51 ≤ signedSum s.key v) +
    flag (51 ≤ signedSum (fun i => !(s.key i)) v))) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    have hn : signedSum (fun i => !(s.key i)) v = -signedSum s.key v := by
      rw [signedSum, signedSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases s.key i <;> simp [cost,z] <;> ring
    rw [hn]
    by_cases h : ¬ |signedSum s.key v| < 51
    · rw [flag_true h]
      rcases le_abs.mp (le_of_not_gt h) with h|h
      · exact (flag_true h).symm.le.trans (le_add_of_nonneg_right (flag_nonneg _))
      · exact (flag_true h).symm.le.trans (le_add_of_nonneg_left (flag_nonneg _))
    · rw [flag_false h]
      exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  · rw [Finset.expect_add_distrib]
    exact (add_le_add (mid_side _) (mid_side _)).trans (by norm_num)


def mid (s : Setup stock) (v : Vector) := ¬ |signedSum s.key (fields v)| < 51

variable (t : Twiddles) (r : RowWords) (a b : Child) (reuse : Bool)

theorem weighted (P : Cipher → Prop) :
    (𝔼 w, flag (live s t r a b reuse w ∧ mid s (seen s t r a b reuse w) ∧
      P (parent s t r a b reuse w))) ≤
      (1/2^18) * 𝔼 w, flag (P (parent s t r a b reuse w)) := by
  let f := fun w => flag (live s t r a b reuse w ∧ mid s (seen s t r a b reuse w) ∧
    P (parent s t r a b reuse w))
  have he (u : Vector) : (𝔼 w, f (vary s t r a b reuse u w)) = 𝔼 w, f w :=
    Fintype.expect_equiv (shuffle s t r a b reuse u) _ _ (fun _ => rfl)
  have ht : (𝔼 w, f w) = 𝔼 w, 𝔼 u, f (vary s t r a b reuse u w) := by
    rw [Finset.expect_comm]
    simp only [he,Fintype.expect_const]
  refine ht.le.trans ?_
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro w _
  simp only [f,live,seen,vary,fixed]
  by_cases h : active (parent s t r a b reuse w)
  · by_cases hp : P (parent s t r a b reuse w)
    · have hc : coeff (parent s t r a b reuse w) (select s t r a b reuse w) = 1 :=
        (direction_exists ⟨[],parent s t r a b reuse w⟩).choose_spec.2 (available _ h)
      simp only [h,true_and,hp,and_true,flag_true trivial,mul_one,trans,Equiv.prodCongr_apply,
        Equiv.coe_addRight,Prod.map,mask_move _ _ _ _ _ _ hc]
      refine le_trans ?_ (mid_mean s)
      exact (Fintype.expect_equiv (Equiv.addLeft (seen s t r a b reuse w)) _ (fun v => flag (mid s v)) (fun _ => rfl)).le
    · simp only [hp,and_false,flag_false not_false,Fintype.expect_const,mul_zero]
      exact le_rfl
  · simp only [h,false_and,flag_false not_false,Fintype.expect_const]
    exact mul_nonneg (by norm_num) (flag_nonneg _)

theorem scale_draw {A C : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSingletonClass A] [MeasurableSingletonClass C] [Countable C]
    (μ : Measure C) [IsProbabilityMeasure μ] (f g : A × C → Prop)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, (𝔼 a, flag (f (a,y))) ≤ c * 𝔼 a, flag (g (a,y))) :
    ((uniform A).prod μ).real (Set.ofPred f) ≤ c * ((uniform A).prod μ).real (Set.ofPred g) := by
  rw [measureReal_def,measureReal_def,Measure.prod_apply_symm ((Set.to_countable _).measurableSet),
    Measure.prod_apply_symm ((Set.to_countable _).measurableSet),
    ← ENNReal.toReal_ofReal hc,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · rw [← Measure.prod_apply_symm ((Set.to_countable _).measurableSet)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
  exact (uniform_mean (fun a => f (a,y))).le.trans
    ((h y).trans (mul_le_mul_of_nonneg_left (uniform_mean (fun a => g (a,y))).symm.le hc))

variable (i j k l : Bool) (rows : RowLaws stock)

def simultaneous (u : Sample) :=
  enabled t reuse i j k l u ∧ mid (setup u.1.1) (picked t reuse i j k l u) ∧
    ksEvent t reuse i j k l (Wide.budget stock) u

theorem moderate :
    (law rows).real (Set.ofPred (simultaneous t reuse i j k l)) ≤ 1/2^48 := by
  have hok : fits 51 (Wide.budget stock) (addressProxy stock) = true := by decide +kernel
  refine (scale_draw (noises rows) _ (ksEvent t reuse i j k l (Wide.budget stock))
    (show (0:ℝ) ≤ 1/2^18 by norm_num) ?_).trans
    ((mul_le_mul_of_nonneg_left (ks_bound rows t reuse i j k l hok) (by norm_num)).trans (by norm_num))
  intro e
  rw [Finset.mul_expect]
  apply compare_pair
  intro f
  apply compare_pair
  intro R
  rw [← Finset.mul_expect]
  exact weighted (withRing (setup f) R) t e.1 (branch f e false i j) (branch f e true k l)
    reuse (fun ct => exceeds (setup f) ct (Wide.budget stock) e.1)

theorem severe :
    (law rows).real (Set.ofPred (ksEvent t reuse i j k l margin)) ≤ 1/2^46 :=
  (ks_bound rows t reuse i j k l margin_ok).trans (by norm_num)

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
