module
public import FormalProof4FHE.TFHE.PBSDormantDiff
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
namespace Dormant

variable (p q : Trial) (m : ℤ)

theorem spread_diff (i : RoundIdx) (x : Stored) (h : Live p.addr i x)
    (hm : m % 2048 ≠ 0) :
    Spreads (fun W => shiftDiff m (p.step i x W false)) := by
  obtain ⟨r,j,hj⟩ := h
  have hb : |digits p.addr i x r j| ≤ 32 := by
    have hu := digits_small p.addr i x r j
    rw [show maxDigit stock = 32 by decide +kernel] at hu
    exact_mod_cast hu
  refine ⟨fun W => shiftDiff m (ideal p.addr i x W), fun z => ?_⟩
  obtain ⟨u, hu⟩ := mask_image _ _ hj hb m hm z
  refine ⟨moveRow r u, fun W l => ?_⟩
  obtain ⟨e,he,hc⟩ := advance_mask p.t p.s p.x p.addr i x (moveRow r u W)
  refine ⟨shiftDiff m e l, ?_, ?_⟩
  · rw [shiftDiff_apply, Pi.sub_apply, rot_apply, value]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_sign, one_mul]
    exact (add_le_add (he _) (he _)).trans (by decide)
  apply ((hc.shifted m) l).trans
  rw [map_add, Pi.add_apply]
  apply Int.ModEq.add_right
  apply (((move_ideal p.addr i x r u W).shifted m) l).trans
  rw [map_add, Pi.add_apply]
  apply Int.ModEq.add_left
  simpa only [Pi.smul_apply, smul_eq_mul] using hu l

def collision (i : RoundIdx) (R : RingTape) :=
  Live p.addr i (p.state R i.val) ∧
    box 60384 (shiftDiff m (p.state R (i.val+1) false))

theorem collision_bound (hm : m % 2048 ≠ 0) :
    (𝔼 R, flag (∃ i, collision p m i R)) ≤ 1/2^70 := by
  apply once
  intro i R
  simp only [collision,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : Live p.addr i (p.state R i.val)
  · simp only [h,true_and]
    exact box_bound (spread_diff p m i _ h hm) (by decide)
  simp only [h,false_and,flag_false not_false,Fintype.expect_const]
  norm_num

theorem last_live (R : RingTape) (n : ℕ) (hn : n ≤ stock.n) (hs : p.started n)
    (hb : box 60384 (shiftDiff m (p.state R n false))) : ∃ i, collision p m i R := by
  induction n with
  | zero => obtain ⟨i,hi,_⟩ := hs; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hn⟩
    by_cases h : Live p.addr i (p.state R i.val)
    · exact ⟨i,h,hb⟩
    rw [p.state_step R i,p.idle R i _ h] at hb
    exact ih (by omega) (((p.started_next i R).mp hs).resolve_right h) hb

def mismatch (k : RoundIdx) := (angle p.addr k - angle q.addr k) % 2048 ≠ 0

theorem all_bound (hk : p.addr.key = q.addr.key) (k : RoundIdx)
    (hs : p.started k.val) (hm : mismatch p q k) :
    (𝔼 R, flag (allCancel p q R stock.n)) ≤ 1/2^70 := by
  let d := angle p.addr k - angle q.addr k
  refine le_trans ?_ (collision_bound p d hm)
  apply Finset.expect_le_expect
  intro R _
  apply monoFlag
  intro hc
  apply last_live p d R k.val k.isLt.le hs
  have h (j : Index) : small 22000 (totalMask p q R k.val j) := by
    have hi : k.val < 630 := k.isLt
    exact (accumulated p q hk R k.val k.isLt.le (fun i h => hc i (h.trans k.isLt)) j).of_eq
      (Int.ModEq.refl _) (by omega)
  intro j
  exact gap_small _ _ _ _ h (cancel_diff p q k _ _ (hc k k.isLt)) (coord j)

theorem self_impossible (R : RingTape) (hs : p.started stock.n)
    (hc : allCancel p p R stock.n) : False := by
  have idle (n : ℕ) (hn : n ≤ stock.n) : ¬p.started n := by
    induction n with
    | zero => rintro ⟨i,hi,_⟩; omega
    | succ n ih =>
      let i : RoundIdx := ⟨n,hn⟩
      intro h
      obtain ⟨z,j,hj⟩ := ((p.started_next i R).mp h).resolve_left (ih (by omega))
      have he := congrFun (hc i i.isLt z) j
      rw [Pi.add_apply,Pi.zero_apply] at he
      omega
  exact idle _ le_rfl hs

end Dormant
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
