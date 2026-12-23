module
public import FormalProof4FHE.TFHE.PBSFiberCollision
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

set_option exponentiation.threshold 1024

variable (p q : Trial) (reuse : Bool)

def testStep (i : RoundIdx) (T : RingTape) :=
  ¬ equalDigits p q i (p.state T i.val) (q.state T i.val) ∧
    fitsAll reuse 262144 (diffMask p q T (i.val+1))

theorem separated_bound : (𝔼 T, flag (∃ i, testStep p q reuse i T)) ≤ 1/2^970 := by
  apply rare
  intro i T
  simp only [testStep,diffMask,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : equalDigits p q i (p.state T i.val) (q.state T i.val)
  · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
    norm_num
  simp only [h,not_false_eq_true,true_and]
  exact Fiber.grid_bound (difference_spread p q i _ _ h) reuse


variable (R : RingTape) (hk : Common p q)
include hk
theorem rewind_gap (hn : ¬ ∃ i, testStep p q reuse i R)
    (n : ℕ) (hu : n ≤ stock.n)
    (hb : fitsAll reuse 262144 (diffMask p q R n)) : identical p q R n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hu⟩
    have hc : equalDigits p q i (p.state R i.val) (q.state R i.val) := by
      by_contra h
      exact hn ⟨i,h,hb⟩
    have prev : fitsAll reuse 262144 (diffMask p q R n) := by
      intro j
      apply exact_close reuse (hb j)
      unfold diffMask
      rw [p.state_step R i,q.state_step R i]
      exact exact_difference p q hk i _ _ hc _ _ _
    intro k hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact ih (by omega) prev k h
    · exact (show k = i from Fin.ext h).symm ▸ hc


def matchEvent (R : RingTape) :=
  ∃ a, pattern (response reuse a (p.state R stock.n)) =
    pattern (response reuse a (q.state R stock.n))

/-- The other operand is existential, so it may be any function of
the shared tape. We make no independence claim about this operand. -/
theorem fixed_bound (k : RoundIdx) (hs : p.started k.val) (hm : mismatch p q k) :
    (𝔼 T, flag (matchEvent p q reuse T)) ≤ 1/2^969 := by
  have hh := add_le_add (Fiber.separated_bound p q reuse) (Fiber.identical_bound p q hk.key k hs hm)
  rw [← Finset.expect_add_distrib] at hh
  refine le_trans ?_ (hh.trans (by norm_num))
  apply Finset.expect_le_expect
  intro T _
  apply flag_union
  rintro ⟨a,ha⟩
  apply or_iff_not_imp_left.mpr
  intro hn
  exact rewind_gap p q reuse T hk hn stock.n le_rfl (extracted _ _ _ _ ha)

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
