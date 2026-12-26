module
public import FormalProof4FHE.TFHE.PBSMosaicVector
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000

def energy : ℝ := 6868872576^630
def floorCost : ℝ := 6859697536^630

theorem lower (x y : Stamp) :
    floorCost * flag (fits 64 (x-y)) ≤ kernel x y := by
  rw [compute]
  by_cases h : fits 64 (x-y)
  · have he : x.1 = y.1 := sub_eq_zero.mp h.1
    rw [flag_true h,mul_one,flag_true he,one_mul]
    have hc : Fintype.card RoundIdx = 630 := Fintype.card_fin _
    have hl := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by norm_num)
      (fun i _ => low (x.2 i) (y.2 i) (h.2 i))
    rw [Finset.prod_const,Finset.card_univ,hc] at hl
    exact hl
  rw [flag_false h,mul_zero]
  exact mul_nonneg (flag_nonneg _) (Finset.prod_nonneg fun i _ => dot_nonneg _ _)

theorem upper (x y : Stamp) :
    kernel x y ≤ energy * flag (fits 4351 (x-y)) := by
  rw [compute]
  by_cases h : x.1 = y.1
  · rw [flag_true h,one_mul]
    by_cases hh : around 4351 (x.2-y.2)
    · rw [flag_true (show fits 4351 (x-y) from ⟨sub_eq_zero.mpr h,hh⟩),mul_one]
      have hc : Fintype.card RoundIdx = 630 := Fintype.card_fin _
      have hl := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => dot_nonneg _ _)
        (fun i _ => high (x.2 i) (y.2 i))
      simp only [show ∀ i, near 4351 (x.2 i - y.2 i) from hh,flag_true trivial,mul_one,
        Finset.prod_const,Finset.card_univ,hc] at hl
      exact hl
    obtain ⟨i,hi⟩ := not_forall.mp hh
    have he : dot (x.2 i) (y.2 i) = 0 := by
      refine le_antisymm ((high _ _).trans ?_) (dot_nonneg _ _)
      change ¬near 4351 (x.2 i - y.2 i) at hi
      rw [flag_false hi,mul_zero]
    rw [show (∏ j, dot (x.2 j) (y.2 j)) = 0 from Finset.prod_eq_zero (Finset.mem_univ i) he]
    exact mul_nonneg (by unfold energy;positivity) (flag_nonneg _)
  rw [flag_false h,zero_mul]
  exact mul_nonneg (by unfold energy;positivity) (flag_nonneg _)
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
