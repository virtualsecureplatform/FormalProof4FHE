module
public import FormalProof4FHE.TFHE.PBSFiveRewind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

/-- With the first three digit sequences fixed, cancellation pins
down the fourth sequence because its integer coefficient is nonzero. -/
theorem fourth_unique (q : Choice) (a b c p v : Trial) (R : RingTape)
    (hp : fullCancel q a b c p R) (hv : fullCancel q a b c v R) :
    identical p v R stock.n := by
  intro i _ l
  funext j
  have he := congrFun (hp i l) j
  have hf := congrFun (hv i l) j
  simp only [combined,mix,combo,Pi.zero_apply] at he hf
  exact mul_left_cancel₀ (ne_of_gt (weight q).1) (sub_left_inj.mp (he.trans hf.symm))

def offset (m : Fin 4097) : ℤ := (m.val:ℤ) - 2048

def degenerate (p : Trial) (R : RingTape) :=
  ∃ m, offset m % 2048 ≠ 0 ∧ ∃ i, collision p (offset m) i R

theorem degenerate_bound (p : Trial) :
    (𝔼 R, flag (degenerate p R)) ≤ 4097/2^70 := by
  refine (sum_bound (fun m R => offset m % 2048 ≠ 0 ∧ ∃ i, collision p (offset m) i R)
    (b := 1/2^70) ?_).trans ?_
  · intro m
    by_cases h : offset m % 2048 ≠ 0
    · refine le_trans ?_ (collision_bound p _ h)
      exact Finset.expect_le_expect fun _ _ => monoFlag And.right
    refine Finset.expect_le Finset.univ_nonempty fun R _ => ?_
    rw [flag_false (fun hc => h hc.1)]
    norm_num
  norm_num

theorem same_angle (p v : Trial) (R : RingTape) (h : ¬ degenerate p R)
    (hk : p.addr.key = v.addr.key) (k : RoundIdx) (hs : p.started k.val)
    (he : identical p v R stock.n) (hb : |angle p.addr k - angle v.addr k| ≤ 2048) :
    (angle p.addr k - angle v.addr k) % 2048 = 0 := by
  by_contra hn
  rw [abs_le] at hb
  let m : Fin 4097 := ⟨(angle p.addr k - angle v.addr k + 2048).toNat,by omega⟩
  have hm : offset m = angle p.addr k - angle v.addr k := by
    unfold offset
    simp only [m]
    omega
  apply h
  refine ⟨m,by rw [hm];exact hn,?_⟩
  rw [hm]
  apply last_live p _ R k.val k.isLt.le hs
  have hdiff (j : Index) : small 22000 ((p.state R k.val false + -(v.state R k.val false)) j) := by
    have hi : k.val < 630 := k.isLt
    rw [← sub_eq_add_neg]
    exact (diff_small p v R hk k.val k.isLt.le (fun i hl => he i (hl.trans k.isLt)) j).of_eq
      (Int.ModEq.refl _) (by omega)
  intro j
  exact gap_small _ _ _ _ hdiff (equal_diff p v k _ _ (he k k.isLt)) (coord j)

variable (s : Setup stock) (t : Twiddles) (r : RowWords)

def exceptionalMask (v : Vector) (R : RingTape) :=
  still v ∨ ∃ j, degenerate (refTrial s t r v j) R

theorem exceptional_bound :
    (𝔼 v, 𝔼 R, flag (exceptionalMask s t r v R)) ≤ 1/2^46 := by
  refine le_trans (b := 𝔼 v, (flag (still v) + (2048:ℝ)*(4097/2^70))) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    have h := sum_bound (fun j R => degenerate (refTrial s t r v j) R)
      (fun j => degenerate_bound _)
    rw [Fintype.card_fin,Nat.cast_ofNat] at h
    refine le_trans ?_ ((add_le_add (le_refl _) h))
    rw [← Fintype.expect_const (ι := RingTape) (a := flag (still v)),← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    exact fun _ _ => flag_union id
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add still_bound le_rfl).trans (by norm_num)

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
