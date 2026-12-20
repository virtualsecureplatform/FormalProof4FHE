module
public import FormalProof4FHE.TFHE.PBSMosaicResult
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber
open Pivot (Col col)

def tiny (d : Direction) := ∀ c, ∃ n : ℤ, |n| ≤ 1 ∧ coeff c d = (n:Z)

theorem sites (d : Direction) :
    (∑ j : Col, History.adjust 0 (col j) (d j.1.1 j.1.2 j.2)) = d := by
  funext i r k
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single ((i,r),k)]
  · simp [History.adjust,col,singleRow]
  · rintro ⟨⟨i',r'⟩,k'⟩ _ hn
    have hm : ¬(i = i' ∧ r = r' ∧ k = k') := by
      rintro ⟨rfl,rfl,rfl⟩
      exact hn rfl
    simp [History.adjust,col,singleRow,hm]
  simp

theorem column (j : Col) : tiny (col j) := by
  intro c
  unfold col
  rw [single_eq]
  split
  · refine ⟨-digitSign _,?_,by rw [Int.cast_neg,mul_one]⟩
    unfold digitSign
    split_ifs <;> decide
  exact ⟨0,by decide,by simp⟩

theorem zero (c : Cipher) : coeff c 0 = 0 := by simp [coeff]

theorem determine (f : Direction → Z)
    (h : ∀ d e u, f (History.adjust d e u) = f d + u * f e)
    (hs : ∀ d, tiny d → f d = 0) (d : Direction) : f d = 0 := by
  have hz : f 0 = 0 := hs 0 fun c => ⟨0,by decide,by rw [zero,Int.cast_zero]⟩
  suffices ∀ s : Finset Col, f (∑ j ∈ s, History.adjust 0 (col j) (d j.1.1 j.1.2 j.2)) = 0 by
    simpa only [sites] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using hz
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,add_comm]
    have he (e w : Direction) (u : Z) : e + History.adjust 0 w u = History.adjust e w u := by
      funext i r k
      simp [History.adjust]
    rw [he,h,ih,hs _ (column j),mul_zero,add_zero]
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
