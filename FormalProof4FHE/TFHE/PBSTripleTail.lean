module
public import FormalProof4FHE.TFHE.PBSTriplePair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Child) (reuse : Bool)

def switchBad (w : Draw3) :=
  ¬ |∑ i, (addr s (keyErrors r) (parent s t r a b reuse w) w.2.2).term i| ≤ 1200/65536

theorem signed :
    (𝔼 w, flag (live s t r a b reuse w ∧ switchBad s t r a b reuse w)) ≤ 1/2^53 := by
  refine le_trans ?_ ((uniform_mask s t r a b reuse
    (fun v => flag (¬ |signedSum s.key (fields v)| < 75)) (fun _ => flag_nonneg _)).trans
    (signed_mean s))
  apply Finset.expect_le_expect
  intro w _
  by_cases h : live s t r a b reuse w ∧ switchBad s t r a b reuse w
  · rw [flag_true h,flag_true h.1,one_mul,seen,fields_eq]
    refine (flag_true ?_).symm.le
    intro hp
    apply h.2
    let l := loaded s (parent s t r a b reuse w) w.2.2
    have hh := Wide.terms l hp
    unfold addr
    simp only [AddressData.term,AddressData.res,fixed_mask] at hh ⊢
    exact hh
  · rw [flag_false h]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)

def now (R : RingTape) (w : Draw3) :=
  trial (withRing s R) t r (parent (withRing s R) t r a b reuse w) w.2.2

theorem represents (R : RingTape) (w : Draw3) :
    Represents s t r (seen (withRing s R) t r a b reuse w) (now s t r a b reuse R w) :=
  ⟨rfl,exact_mask (withRing s R) t r _ w.2.2,rfl,rfl,trialStep (withRing s R) t r _ w.2.2⟩

theorem gadget (hk : FitsKey joint s) :
    (𝔼 R, 𝔼 w, flag (live (withRing s R) t r a b reuse w ∧ issue (now s t r a b reuse R w) R)) ≤ 5/2^43 := by
  refine le_trans (b := 𝔼 R, 𝔼 v, flag (someCell s t r v R)) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    refine le_trans ?_ (uniform_mask (withRing s R) t r a b reuse
      (fun v => flag (someCell s t r v R)) (fun _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro w _
    by_cases h : live (withRing s R) t r a b reuse w ∧ issue (now s t r a b reuse R w) R
    · have hp : someCell s t r (seen (withRing s R) t r a b reuse w) R :=
        ⟨_,_,represents s t r a b reuse R w,⟨hk.low,hk.high⟩,rfl,h.2⟩
      rw [flag_true h,flag_true hp,flag_true h.1,one_mul]
    · rw [flag_false h]
      exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty (fun v _ => cells_bound s t r v)

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
