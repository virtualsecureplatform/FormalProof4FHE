module
public import FormalProof4FHE.TFHE.PBSFiveCancel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant
variable (q : Choice) (p₁ p₂ p₃ p₄ : Trial)

def maskSum (R : RingTape) (n : ℕ) :=
  mix q (p₁.state R n false) (p₂.state R n false)
    (p₃.state R n false) (p₄.state R n false)

def cancelAt (R : RingTape) (i : RoundIdx) :=
  vanishes q p₁ p₂ p₃ p₄ i (p₁.state R i.val) (p₂.state R i.val)
    (p₃.state R i.val) (p₄.state R i.val)

def selected (i : RoundIdx) (R : RingTape) :=
  ¬ cancelAt q p₁ p₂ p₃ p₄ R i ∧ nearZero 2000000 (maskSum q p₁ p₂ p₃ p₄ R (i.val+1))

set_option exponentiation.threshold 512 in
theorem selected_bound :
    (𝔼 T, flag (∃ i, selected q p₁ p₂ p₃ p₄ i T)) ≤ 1/2^290 := by
  refine (sum_bound (selected q p₁ p₂ p₃ p₄) (b := 1/2^300) ?_).trans ?_
  · intro i
    rw [refresh _ i]
    apply Finset.expect_le Finset.univ_nonempty
    intro R _
    simp only [selected,maskSum,cancelAt,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
    by_cases h : vanishes q p₁ p₂ p₃ p₄ i (p₁.state R i.val) (p₂.state R i.val)
      (p₃.state R i.val) (p₄.state R i.val)
    · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
      norm_num
    simp only [h,not_false_eq_true,true_and]
    exact Five.grid_bound (spread q p₁ p₂ p₃ p₄ i _ _ _ _ h)
  rw [Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num

variable (hk : p₁.addr.key = p₄.addr.key) (hl : p₂.addr.key = p₄.addr.key)
  (hm : p₃.addr.key = p₄.addr.key) (R : RingTape)
include hk hl hm

theorem rewind (hn : ¬ ∃ i, selected q p₁ p₂ p₃ p₄ i R) (n : ℕ) (hu : n ≤ stock.n)
    (hb : nearZero (2000000 - 408*n) (maskSum q p₁ p₂ p₃ p₄ R n)) :
    ∀ i : RoundIdx, i.val < n → cancelAt q p₁ p₂ p₃ p₄ R i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hu⟩
    have hc : cancelAt q p₁ p₂ p₃ p₄ R i := by
      by_contra h
      exact hn ⟨i,h,fun j => (hb j).of_eq (Int.ModEq.refl _) (by omega)⟩
    have ht : nearZero (2000000 - 408*n) (maskSum q p₁ p₂ p₃ p₄ R n) := by
      intro j
      have hd : small 408 (2 * maskSum q p₁ p₂ p₃ p₄ R n (Double.index j) -
          2 * maskSum q p₁ p₂ p₃ p₄ R (n+1) (Double.index j)) := by
        unfold maskSum
        rw [p₁.state_step R i,p₂.state_step R i,p₃.state_step R i,p₄.state_step R i]
        exact bounded_drift q p₁ p₂ p₃ p₄ hk hl hm i _ _ _ _ hc _ _
      have he := hd.add (hb j)
      rw [sub_add_cancel] at he
      exact he.of_eq (Int.ModEq.refl _) (by omega)
    intro k hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact ih (by omega) ht k h
    exact (show k = i from Fin.ext h).symm ▸ hc

def fullCancel (a : Choice) (x y z w : Trial) (U : RingTape) :=
  ∀ j, cancelAt a x y z w U j

theorem alternative (h : oddRelation q (doubled (p₁.state R stock.n)) (doubled (p₂.state R stock.n))
    (doubled (p₃.state R stock.n)) (doubled (p₄.state R stock.n))) :
    (∃ i, selected q p₁ p₂ p₃ p₄ i R) ∨ fullCancel q p₁ p₂ p₃ p₄ R := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hb := extracted q _ _ _ _ h
  exact fun j => rewind q p₁ p₂ p₃ p₄ hk hl hm R hn stock.n le_rfl
    (fun k => (hb k).of_eq (Int.ModEq.refl _) (by norm_num [show stock.n = 630 by rfl])) j j.isLt

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
