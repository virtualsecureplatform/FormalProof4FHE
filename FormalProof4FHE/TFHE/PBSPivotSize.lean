module
public import FormalProof4FHE.TFHE.PBSPivotPack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber

abbrev Data (U : Finset Col) := ∀ j : Site, Fin (radix (parts U j))

theorem total_size (U : Finset Col) : ∑ j : Site, (parts U j).card = U.card := by
  have he : Finset.univ.filter (fun j : Col => j ∈ U) = U := by ext; simp
  have hu : (∑ j : Col, if j ∈ U then (1:ℕ) else 0) = U.card := by
    rw [Finset.sum_boole,he,Nat.cast_id]
  rw [← hu]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [parts,Finset.sum_boole,Nat.cast_id]

theorem local_size (s : Finset Slot) :
    (radix s:ℝ) ≤ 9/4 * (4/3:ℝ)^s.card := by
  have h : s.card ≤ 2 := by
    refine (Finset.card_le_univ s).trans ?_
    rw [Fintype.card_fin]
    decide
  unfold radix
  generalize s.card = n at *
  interval_cases n <;> norm_num

set_option exponentiation.threshold 20000 in
theorem count (U : Finset Col) (h : U.card ≤ 4210) : Fintype.card (Data U) ≤ 4^2487 := by
  have hu (j : Site) : 0 ≤ (radix (parts U j):ℝ) := Nat.cast_nonneg _
  have hr := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => hu j) (fun j _ => local_size (parts U j))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum,
    total_size,show Fintype.card Site = 2758 by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];rfl] at hr
  have hl := pow_le_pow_right₀ (show (1:ℝ) ≤ 4/3 by norm_num) h
  have hb : (∏ j : Site, (radix (parts U j):ℝ)) ≤ 4^2487 :=
    hr.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans (by norm_num))
  rw [show Fintype.card (Data U) = ∏ j, radix (parts U j) by
    simp only [Data,Fintype.card_pi,Fintype.card_fin]]
  exact_mod_cast hb

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
