module
public import FormalProof4FHE.TFHE.PBSMixedCountNumbers
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

/-- Only the natural-number recurrence is used as a counting certificate. -/
def represents (L : List C) (p : ℕ) :=
  ∀ x y : C, paths L (x,y) = get p x y

theorem zero : represents [] 1 := by
  intro x y
  rw [first,paths]
  rfl

theorem one {L : List C} {m n : ℕ} (hm : represents L m) (a : C) (hc : agrees m n a) :
    represents (a::L) n := by
  intro x y
  rw [paths,Fin.sum_univ_four,hc,
    show mark a 0 = (0,a) from rfl, show mark a 1 = (a,0) from rfl,
    show mark a 2 = (0,0) from rfl, show mark a 3 = (-a,0) from rfl]
  simp only [Prod.mk_sub_mk,sub_zero,sub_neg_eq_add,hm _ _]

theorem exact_run (a : C) {m n : ℕ} {L : List C} (hm : represents L m) (hc : valid a m n) :
    represents (List.replicate n a ++ L) (run a m n) := by
  induction n with
  | zero => exact hm
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    exact one (ih (fun i => hc i.castSucc)) a (hc (Fin.last j))

theorem table {j : ℕ} (hj : j = 4 ∨ j = 8 ∨ j = 11) :
    represents (row j 1) (balanced j) := by
  have hu : valid 1 (run (-1) 1 j) j := by
    rcases hj with rfl|rfl|rfl
    · exact up4
    · exact up8
    exact up11
  have hh : valid (-1) 1 j := fun i => down ⟨i.val,by omega⟩
  have hd := exact_run (-1) zero hh
  rw [List.append_nil] at hd
  exact exact_run 1 hd hu

theorem exact_value (a : C) {m n : ℕ} (hm : m = 4 ∨ m = 8 ∨ m = 11)
    (hn : n = 4 ∨ n = 8 ∨ n = 11) :
    paths (row m 1 ++ row n a) 0 = value a m n := by
  rw [scaled,value]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [table hm _ _,table hn _ _]
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
