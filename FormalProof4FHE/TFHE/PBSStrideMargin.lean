module
public import FormalProof4FHE.TFHE.PBSStrideSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant
theorem terms (s : Setup stock) (h : |signedSum s.key (lowField s)| < 195/2) :
    |∑ i, (s.address 0 0).term i| ≤ 1560/65536 := by
  have he : signedSum s.key (lowField s) = (∑ i, (s.address 0 0).term i)*4096 := by
    rw [signedSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [cost, z, field_eq, AddressData.term, show stock.lowBits = 16 by rfl,
      show (s.address 0 0).key = s.key by rfl]
    cases s.key i <;> norm_num <;> ring
  rw [he, abs_mul] at h
  norm_num at h
  linarith


section
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Tree)
def large (W : SwitchMasks) :=
  ¬ |∑ i, (addr s (keyErrors r) (query s t r a b W) W).term i| ≤ 1560/65536

theorem signed :
    (𝔼 W, flag (Shiftable (record s t r a b W) ∧ large s t r a b W)) ≤ 1/2^45 := by
  let g := fun v => flag (¬ |signedSum s.key (fields v)| < 195/2)
  refine le_trans (b := 𝔼 W, flag (Shiftable (record s t r a b W)) *
    g (observed s t r a b W)) ?_ ?_
  · apply Finset.expect_le_expect
    intro W _
    by_cases h : Shiftable (record s t r a b W) ∧ large s t r a b W
    · rw [flag_true h,flag_true h.1,one_mul,observed]
      unfold g
      rw [fields_eq]
      refine (flag_true ?_).symm.le
      intro hp
      apply h.2
      have hh := terms (loaded s (query s t r a b W) W) hp
      unfold addr
      simp only [AddressData.term,AddressData.res,fixed_mask] at hh ⊢
      exact hh
    rw [flag_false h]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  apply perm_bound _ (fun y => perm s t r a b (vector y))
  intro W
  change (𝔼 y, flag (Shiftable (record s t r a b (translate s t r a b (vector y) W))) *
    g (observed s t r a b (translate s t r a b (vector y) W))) ≤ _
  by_cases h : Shiftable (record s t r a b W)
  · simp only [record_eq,flag_true h,one_mul,observed_move s t r a b _ W h,g,field_add]
    exact signed_mean _ _
  simp only [record_eq,flag_false h,zero_mul,Fintype.expect_const]
  norm_num
end

def budget (p : Params) : ℚ := switchRadius p +
  (((halfStep (p.lowBits - 11) : ℚ) + 1/2) / 2^p.lowBits + 1560/65536) + 2/48

theorem budget_ok : fits 53 (budget stock) (addressProxy stock) = true := by decide +kernel

variable {p : Params} {u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] {m : NoiseModel p u μ}

theorem address_near {z : ℤ} (a b : Bool) (l : Lookup m (fun _ => z) positive)
    (hp : valid p = true) (x : Ω)
    (hin : Within z (Gate.nand.center a b) (2/48))
    (hr : |m.ks.partialSum (ksTerms p) x| < 1/8 - (budget p:ℝ))
    (hs : |∑ i, (m.addr x).term i| ≤ 1560/65536)
    : Near a b (m.addr x).index := by
  obtain ⟨e,hm,he⟩ := hin
  have ha : |m.addressError x + (e:ℝ)/2^32| < 1/8 := by
    have h := add_le_add (modSwitch_remainder (m.addr x)) hs
    have ht := abs_add_le (modSwitchError (m.addr x) - ∑ i, (m.addr x).term i) (∑ i, (m.addr x).term i)
    rw [sub_add_cancel] at ht
    simp only [NoiseModel.addressError,add_assoc]
    refine (abs_add_le _ _).trans_lt ?_
    apply add_lt_of_lt_sub_right
    refine hr.trans_le (sub_le_sub_left ?_ _)
    unfold budget
    push_cast
    rw [← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (switchError_le _) (ht.trans h))) (he.le.trans (by norm_num)))
  obtain ⟨i,hi⟩ := l.index hp x
  obtain ⟨j,hj⟩ := Int.modEq_iff_add_fac.mp hm
  have hj' := congrArg (fun z : ℤ => (z:ℝ)) hj
  push_cast at hj'
  have hv : SamePhase ((Gate.nand.center a b:ℝ)/2^32 + (m.addressError x + (e:ℝ)/2^32))
      (((m.addr x).index:ℝ)/2048) := by
    refine ⟨i+j,?_⟩
    push_cast
    linarith only [hi,hj']
  obtain ⟨z,hz⟩ := hv
  refine ⟨z,?_⟩
  rw [abs_lt] at ha ⊢
  exact_mod_cast (show -((2:ℝ)^29) < (((m.addr x).index:ℝ) + 2048*z)*2^21 - Gate.nand.center a b ∧
    (((m.addr x).index:ℝ) + 2048*z)*2^21 - Gate.nand.center a b < 2^29 by
    constructor <;> linarith only [ha,hz])


end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
