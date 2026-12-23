module
public import FormalProof4FHE.TFHE.PBSDirectHistory
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Tree)

def fields (v : Vector) : RoundIdx → Fin 32 := fun i => ((v i).val : Fin 32)

theorem reduce_mean (f : (RoundIdx → Fin 32) → ℝ) :
    (𝔼 v, f (fields v)) = 𝔼 y, f y := by
  let lift (y : RoundIdx → Fin 32) : Vector := fun i => ((y i).val : Z)
  have he (y : RoundIdx → Fin 32) :
      (𝔼 v, f (fields v + y)) = 𝔼 v, f (fields v) := by
    refine Fintype.expect_equiv (Equiv.addRight (lift y)) _ _ fun v => congrArg f ?_
    funext i
    change fields v i + y i = fields (v + lift y) i
    apply Fin.ext
    simp only [fields,Pi.add_apply,lift,Fin.val_add,Fin.val_natCast]
    omega
  have ht (v : Vector) :
      (𝔼 y, f (fields v + y)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.addLeft (fields v)) _ _ (fun _ => rfl)
  have hc := Finset.expect_comm Finset.univ Finset.univ
    (fun (y : RoundIdx → Fin 32) v => f (fields v + y))
  simpa only [he,ht,Fintype.expect_const] using hc

theorem signed_mean :
    (𝔼 v, flag (¬ |signedSum s.key (fields v)| < 75)) ≤ 1/2^53 := by
  rw [reduce_mean (fun y => flag (¬ |signedSum s.key y| < 75))]
  refine le_trans (b := 𝔼 v, (flag (75 ≤ signedSum s.key v) +
    flag (75 ≤ signedSum (fun i => !(s.key i)) v))) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    have hn : signedSum (fun i => !(s.key i)) v = -signedSum s.key v := by
      rw [signedSum, signedSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases s.key i <;> simp [cost,z] <;> ring
    rw [hn]
    by_cases h : ¬ |signedSum s.key v| < 75
    · rw [flag_true h]
      rcases le_abs.mp (le_of_not_gt h) with h|h
      · exact (flag_true h).symm.le.trans (le_add_of_nonneg_right (flag_nonneg _))
      · exact (flag_true h).symm.le.trans (le_add_of_nonneg_left (flag_nonneg _))
    · rw [flag_false h]
      exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  · rw [Finset.expect_add_distrib]
    exact (add_le_add (Wide.side _) (Wide.side _)).trans (by norm_num)

theorem fields_eq (ct : Cipher) (W : SwitchMasks) :
    fields (mask s (keyErrors r) ct W) = lowField (loaded s ct W) := by
  funext i
  have hv : (((mask s (keyErrors r) ct W i).val):ℤ) =
      ((loaded s ct W).address 0 0).mask i := by
    have h := addr_val s (keyErrors r) ct W (some i)
    change _ = (addr s (keyErrors r) ct W).mask i at h
    exact h.trans (congrFun (fixed_mask _ _ _) i)
  rw [fields,lowField,← hv,Int.cast_natCast]

def largeSwitch (W : SwitchMasks) :=
  ¬ |∑ i, (addr s (keyErrors r) (query s t r a b W) W).term i| ≤ 1200/65536

theorem signed :
    (𝔼 W, flag (Free (record s t r a b W) ∧ largeSwitch s t r a b W)) ≤ 1/2^53 := by
  refine le_trans ?_ ((dominate s t r a b
    (fun v => flag (¬ |signedSum s.key (fields v)| < 75)) (fun _ => flag_nonneg _)).trans
    (signed_mean s))
  apply Finset.expect_le_expect
  intro W _
  by_cases h : Free (record s t r a b W) ∧ largeSwitch s t r a b W
  · rw [flag_true h,flag_true h.1,one_mul,observed,fields_eq]
    refine (flag_true ?_).symm.le
    intro hp
    apply h.2
    let l := loaded s (query s t r a b W) W
    have hh := Wide.terms l hp
    unfold addr
    simp only [AddressData.term,AddressData.res,fixed_mask] at hh ⊢
    exact hh
  · rw [flag_false h]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
