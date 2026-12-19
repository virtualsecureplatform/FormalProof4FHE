module
public import FormalProof4FHE.TFHE.PBSThirdDifference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

variable (p q : Trial)

def diffMask (R : RingTape) (n : ℕ) := p.state R n false - q.state R n false

def separated (i : RoundIdx) (T : RingTape) :=
  ¬ equalDigits p q i (p.state T i.val) (q.state T i.val) ∧
    avoidsAll 109000 (diffMask p q T (i.val+1))

def identical (R : RingTape) (n : ℕ) :=
  ∀ i : RoundIdx, i.val < n → equalDigits p q i (p.state R i.val) (q.state R i.val)

theorem separated_bound : (𝔼 T, flag (∃ i, separated p q i T)) ≤ 1/2^70 := by
  apply once
  intro i T
  simp only [separated,diffMask,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : equalDigits p q i (p.state T i.val) (q.state T i.val)
  · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
    norm_num
  simp only [h,not_false_eq_true,true_and]
  exact (grid_bound (difference_spread p q i _ _ h)).trans (by norm_num)

variable (R : RingTape) (hk : p.addr.key = q.addr.key)
include hk

/-- A last unequal pair of digit polynomials would have to miss the gap
at every tested coordinate. Equal later digits can reduce the gap by at
most 34 units per round through the two Stockham approximations. -/
theorem rewind_gap (hn : ¬ ∃ i, separated p q i R)
    (n : ℕ) (hu : n ≤ stock.n)
    (hb : avoidsAll (109000 + 34*n) (diffMask p q R n)) : identical p q R n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hu⟩
    have hc : equalDigits p q i (p.state R i.val) (q.state R i.val) := by
      by_contra h
      exact hn ⟨i,h,fun j d hd => hb j d (by omega)⟩
    have prev : avoidsAll (109000 + 34*n) (diffMask p q R n) := by
      intro j
      apply avoids_rewind (hb j) _ (by omega)
      unfold diffMask
      rw [p.state_step R i,q.state_step R i]
      exact equal_step p q i _ _ hk hc _ _
    intro k hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact ih (by omega) prev k h
    · exact (show k = i from Fin.ext h).symm ▸ hc

theorem diff_small (n : ℕ) (hn : n ≤ stock.n) (h : identical p q R n) (j : Index) :
    small (34*n) (diffMask p q R n j) := by
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    simp [diffMask,Trial.state_zero,firstAcc,store,Words.shift,Words.extend,table,Int.ModEq]
  | succ n ih =>
    let i : RoundIdx := ⟨n,hn⟩
    have ht := ih (by omega) fun k hlt => h k (by omega)
    have hu : small 34 (diffMask p q R (n+1) j - diffMask p q R n j) := by
      unfold diffMask
      rw [p.state_step R i,q.state_step R i]
      exact equal_step p q i _ _ hk (h i (Nat.lt_succ_self n)) _ j
    have hv := hu.add ht
    rw [sub_add_cancel] at hv
    exact hv.of_eq (Int.ModEq.refl _) (by omega)

theorem identical_bound (k : RoundIdx) (hs : p.started k.val) (hm : mismatch p q k) :
    (𝔼 T, flag (identical p q T stock.n)) ≤ 1/2^70 := by
  let d := angle p.addr k - angle q.addr k
  refine le_trans ?_ (collision_bound p d hm)
  apply Finset.expect_le_expect
  intro T _
  apply monoFlag
  intro hc
  apply last_live p d T k.val k.isLt.le hs
  have h (j : Index) : small 22000 ((p.state T k.val false + -(q.state T k.val false)) j) := by
    have hi : k.val < 630 := k.isLt
    rw [← sub_eq_add_neg]
    exact (diff_small p q T hk k.val k.isLt.le (fun i h => hc i (h.trans k.isLt)) j).of_eq
      (Int.ModEq.refl _) (by omega)
  intro j
  exact gap_small _ _ _ _ h (equal_diff p q k _ _ (hc k k.isLt)) (coord j)

theorem same_bound (k : RoundIdx) (hs : p.started k.val) (hm : mismatch p q k) :
    (𝔼 T, flag (sameBits (doubled (p.state T stock.n)) (doubled (q.state T stock.n)))) ≤
      1/2^69 := by
  have hh := add_le_add (separated_bound p q) (identical_bound p q hk k hs hm)
  rw [← Finset.expect_add_distrib] at hh
  refine le_trans ?_ (hh.trans (by norm_num))
  apply Finset.expect_le_expect
  intro T _
  apply flag_union
  intro hl
  apply or_iff_not_imp_left.mpr
  intro hn
  apply rewind_gap p q T hk hn stock.n le_rfl
  intro i d hd
  exact extracted_gap _ _ hl i d (hd.trans (by norm_num [show stock.n = 630 by rfl]))

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
