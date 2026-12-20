module
public import FormalProof4FHE.TFHE.PBSPanelSpan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
variable (x c : Cipher) (R : Col → Cipher) (g : Suffix → Col)

/-- Row j keeps exactly the signed digits on the groups it reads. -/
def grouped :=
  ∀ j i r, Direct.digit i r (R j) =
    if takeAt j (g i) then Direct.digit i r c else 0

variable (hg : grouped c R g)

theorem single (i : Suffix) (r : Fin stock.ksRows) (m : Fin (halfStep stock.ksBits)) (a : Z)
    (h : Direct.digit i r x = 0) :
    coeff x (singleRow i r m a) = 0 := by
  rw [single_eq,h,show digitSign 0 = 0 by rfl,Int.cast_zero,neg_zero,zero_mul]

include hg

theorem subrow (i : Suffix) (r : Fin stock.ksRows)
    (m : Fin (halfStep stock.ksBits)) (a : Z) (j : Col) :
    coeff (R j) (singleRow i r m a) =
      if takeAt j (g i) then coeff c (singleRow i r m a) else 0 := by
  by_cases h : takeAt j (g i)
  · rw [ite_eq_left h,single_eq,single_eq,hg j i r,ite_eq_left h]
  rw [ite_eq_right h]
  exact single _ _ _ _ _ ((hg j i r).trans (ite_eq_right h))

theorem component (i : Suffix) (r : Fin stock.ksRows)
    (m : Fin (halfStep stock.ksBits)) (a : Z) :
    coeff c (singleRow i r m a) = ∑ j, weight j * coeff (R j) (singleRow i r m a) := by
  calc
    _ = (∑ j, if takeAt j (g i) then weight j else 0) * coeff c (singleRow i r m a) :=
      by rw [total,one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [subrow c R g hg,ite_mul,mul_ite,mul_zero,zero_mul]

theorem dependence : span c R := by
  intro d
  let part (j : Pivot.Col) := History.adjust 0 (Pivot.col j) (d j.1.1 j.1.2 j.2)
  suffices ∀ s : Finset Pivot.Col, coeff c (∑ j ∈ s, part j) =
      ∑ l, weight l * coeff (R l) (∑ j ∈ s, part j) by
    simpa only [part,Minor.sites] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [Minor.zero]
  | @insert j s hj ih =>
    have ha (e w : Direction) (u : Z) : e + History.adjust 0 w u = History.adjust e w u := by
      funext i r k
      simp [History.adjust]
    rw [Finset.sum_insert hj,add_comm]
    unfold part at *
    rw [ha,History.linear,ih]
    have hp : coeff c (Pivot.col j) = ∑ l, weight l * coeff (R l) (Pivot.col j) :=
      component c R g hg j.1.1 j.1.2 j.2 1
    rw [hp,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [History.linear,mul_add,mul_left_comm (weight l)]
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
