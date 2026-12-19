module
public import FormalProof4FHE.TFHE.PBSMergeTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
/-- A rotation moving every coefficient of the sign test by at most
60,384 word units is the identity modulo 2048. -/
theorem rigid (a : AddressData stock) (m : ℤ)
    (h : ∀ j, small 60384 (shiftDiff m (firstAcc positive a true) j)) :
    m % 2048 = 0 := by
  let r := -nearest (a.body - a.correction.tdiv 2) (stock.lowBits - 11)
  let c := table positive true
  have he : Congr (firstAcc positive a true) (rot r c) :=
    fun _ => Int.emod_emod _ _
  have ht (j : Index) : small 60384 (shiftDiff m (rot r c) j) :=
    (h j).of_eq ((he.shifted _ j).symm) le_rfl
  have hu (j : Index) : small 60384 (shiftDiff m c j) := by
    have hv := rotate_small ht (-r) j
    rw [shiftDiff_apply,map_sub,rot_rot,rot_rot,rot_rot,neg_add_cancel,
        show -r + m + r = m by ring,rot_period 0 c (by decide)] at hv
    exact hv
  have hv (j : Index) : sign ((j.val:ℤ)-m) = 1 := by
    obtain ⟨z,hz,heq⟩ := hu j
    rw [shiftDiff_apply,Pi.sub_apply,rot_apply,value] at heq
    simp only [c,table,positive,encodeWord,ite_true] at heq
    rw [abs_le] at hz
    unfold sign at *
    split <;> first | rfl | norm_num [Int.ModEq] at heq; omega
  have h₀ := hv 0
  have h₁ := hv ⟨1023,by decide⟩
  norm_num [sign] at h₀ h₁
  omega

theorem body (p q : Trial) (i : RoundIdx) (x : Stored) (h : equalDigits p q i x x)
    (j : Index) :
    small 16384 ((shiftDiff (angle p.addr i) (x true) +
      shiftDiff (angle q.addr i) (-(x true))) j) := by
  let u := difference p.addr i x true j
  let v := difference q.addr i x true j
  have he : expandedWord u 6 3 = expandedWord v 6 3 := by
    rw [← signedDigit_sum,← signedDigit_sum]
    apply Finset.sum_congr rfl
    intro r _
    have ht : signedDigit 6 3 u r = signedDigit 6 3 v r := congrFun (h (true,r)) j
    rw [ht]
  have ht := (round_small u).add (round_small v).neg
  rw [he,← sub_eq_add_neg,sub_sub_sub_cancel_right] at ht
  unfold u v at ht
  rw [diff_eq,diff_eq] at ht
  rw [map_neg,← sub_eq_add_neg,Pi.sub_apply]
  apply ht.of_eq _ le_rfl
  exact (Int.ModEq.sub (Int.emod_emod _ _) (Int.emod_emod _ _)).symm

theorem original (p q : Trial) (i : RoundIdx)
    (h : equalDigits p q i (firstAcc positive p.addr) (firstAcc positive p.addr)) :
    (angle p.addr i - angle q.addr i) % 2048 = 0 := by
  apply rigid p.addr
  apply gap_small _ _ _ _ _ (body p q i _ h)
  intro j
  rw [add_neg_cancel,Pi.zero_apply]
  exact ⟨0,by decide,Int.ModEq.refl _⟩
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
