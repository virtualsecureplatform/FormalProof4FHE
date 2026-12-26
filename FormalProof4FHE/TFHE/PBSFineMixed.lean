module
public import FormalProof4FHE.TFHE.PBSFineMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

abbrev Pair := Bin × Bin

def grid (x : ℤ) (r : Fin 3) (p : Pair) :=
  tilt (decide (edge x r p.1)) (bin (shifted x r p.1) r p.2)

theorem submean (x : ℤ) (r : Fin 3) (u : Bin) :
    (𝔼 y, Real.exp (grid x r (u,y))) ≤ (cost (decide (edge x r u)):ℝ)/1000000 := by
  have h := level_mean (decide (edge x r u))
  exact (Fintype.expect_equiv (bin (shifted x r u) r) _ _ (fun _ => rfl)).le.trans h

theorem unique (x : ℤ) (r : Fin 3) : ∃ u, ∀ y, edge x r y → y = u := by
  by_cases h : ∃ u, edge x r u
  · obtain ⟨u,hu⟩ := h
    exact ⟨u,fun y hy => at_most_one x r y u hy hu⟩
  exact ⟨0,fun y hy => False.elim (h ⟨y,hy⟩)⟩

theorem mixture (x : ℤ) (r : Fin 3) :
    (𝔼 p, Real.exp (grid x r p)) ≤ Real.exp (13995/1000000) := by
  obtain ⟨u,hu⟩ := unique x r
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans (b := 𝔼 v, ((1014072:ℝ) + if v = u then 1329 else 0)/1000000) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    refine (submean x r v).trans ?_
    by_cases h : edge x r v
    · have he := hu v h
      subst v
      norm_num [cost,h]
    by_cases e : v = u
    · subst v;norm_num [cost,h]
    norm_num [cost,h,e]
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Fintype.card_fin]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 13995/1000000 by norm_num) 4)
  norm_num [Finset.sum_range_succ,Nat.factorial]

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
