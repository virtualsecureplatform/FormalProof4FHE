module
public import FormalProof4FHE.TFHE.PBSDormantLast
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
namespace Dormant

theorem rotate_small {b : ℤ} {x : Poly} (h : ∀ i, small b (x i)) (r : ℤ) (i : Index) :
    small b (rot r x i) := by
  rw [rot_apply,value,sign]
  split
  · rw [one_mul]; exact h _
  · rw [neg_one_mul]; exact (h _).neg

theorem round_small (x : ℤ) : small 8192 (x - expandedWord x 6 3) := by
  obtain ⟨k,hk⟩ := decomposition x 6 3 14
  change x - expandedWord x 6 3 = roundingError x 14 + 2^32*k at hk
  refine ⟨roundingError x 14,?_,(Int.modEq_iff_add_fac.mpr ⟨k,hk⟩).symm⟩
  rw [abs_le]
  norm_num [roundingError,halfStep]
  omega

theorem live_diff (a : AddressData stock) (i : RoundIdx) (x : Stored)
    (h : ¬ Live a i x) (b : Bool) (j : Index) :
    small 8192 (shiftDiff (angle a i) (x b) j) := by
  let v := difference a i x b j
  have hz (r : Fin 3) : signedDigit 6 3 v r = 0 :=
    not_ne_iff.mp fun hn => h ⟨(b,r),j,hn⟩
  have he := signedDigit_sum 6 3 v
  simp only [hz,zero_mul,Finset.sum_const_zero] at he
  have ht := round_small v
  rw [← he,sub_zero] at ht
  exact ht.of_eq (by unfold v; rw [diff_eq]; exact (Int.emod_emod _ _).symm) le_rfl

theorem initial_live (a : AddressData stock) (i : RoundIdx)
    (h : angle a i % 2048 ≠ 0) : Live a i (firstAcc positive a) := by
  by_contra hn
  let r := -nearest (a.body - a.correction.tdiv 2) (stock.lowBits - 11)
  let c := table positive true
  have he : Congr (firstAcc positive a true) (rot r c) :=
    fun _ => Int.emod_emod _ _
  have ht (j : Index) : small 8192 (shiftDiff (angle a i) (rot r c) j) :=
    (live_diff _ _ _ hn true j).of_eq ((he.shifted _ j).symm) le_rfl
  have hu (j : Index) : small 8192 (shiftDiff (angle a i) c j) := by
    have hv := rotate_small ht (-r) j
    rw [shiftDiff_apply,map_sub,rot_rot,rot_rot,rot_rot,neg_add_cancel,
        show -r + angle a i + r = angle a i by ring,rot_period 0 c (by decide)] at hv
    exact hv
  have hv (j : Index) : sign ((j.val:ℤ)-angle a i) = 1 := by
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

theorem cancel_diff (p q : Trial) (i : RoundIdx) (x y : Stored) (h : cancel p q i x y)
    (j : Index) : small 16384 ((shiftDiff (angle p.addr i) (x false) +
      shiftDiff (angle q.addr i) (y false)) j) := by
  let u := difference p.addr i x false j
  let v := difference q.addr i y false j
  have he : expandedWord u 6 3 + expandedWord v 6 3 = 0 := by
    rw [← signedDigit_sum,← signedDigit_sum,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro r _
    have ht : signedDigit 6 3 u r + signedDigit 6 3 v r = 0 := congrFun (h (false,r)) j
    rw [← add_mul,ht,zero_mul]
  have ht := (round_small u).add (round_small v)
  rw [sub_add_sub_comm,he,sub_zero] at ht
  unfold u v at ht
  rw [diff_eq,diff_eq] at ht
  rw [Pi.add_apply]
  apply ht.of_eq _ le_rfl
  exact (Int.ModEq.add (Int.emod_emod _ _) (Int.emod_emod _ _)).symm


theorem gap_small (u v : ℤ) (x y : Poly)
    (h : ∀ j, small 22000 ((x+y) j))
    (hd : ∀ j, small 16384 ((shiftDiff u x + shiftDiff v y) j)) (j : Index) :
    small 60384 (shiftDiff (u-v) x j) := by
  have hh (l : Index) : small 60384 ((rot u x - rot v x) l) := by
    have ha := ((hd l).add (h l)).add (rotate_small h v l).neg
    have he : (shiftDiff u x + shiftDiff v y) l + (x+y) l + -(rot v (x+y) l) =
        (rot u x - rot v x) l := by
      simp only [shiftDiff_apply,map_add,Pi.add_apply,Pi.sub_apply]
      ring
    rw [he] at ha
    exact ha
  have ht := rotate_small hh (-v) j
  rw [map_sub,rot_rot,rot_rot,neg_add_cancel,rot_period 0 x (by decide),show -v+u = u-v by ring] at ht
  exact ht

end Dormant
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
