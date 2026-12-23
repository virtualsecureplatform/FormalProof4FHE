module
public import FormalProof4FHE.TFHE.PBSFiveUnique
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

abbrev Menu := Fin 2048 × Fin 2048 × Fin 2048 × Fin 2048

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (u v w : Vector)
def oddPath (L : Menu × Choice) (x : Vector) (R : RingTape) :=
  oddRelation L.2 (Double.result s t r u L.1.1 R)
    (Double.result s t r v L.1.2.1 R) (Double.result s t r w L.1.2.2.1 R)
    (Double.result s t r x L.1.2.2.2 R)

set_option exponentiation.threshold 512 in
theorem odd_path_bound (L : Menu × Choice) :
    (𝔼 x, 𝔼 R, flag (¬ exceptionalMask s t r x R ∧ oddPath s t r u v w L x R)) ≤
      1/2^175 := by
  let a := refTrial s t r u L.1.1
  let b := refTrial s t r v L.1.2.1
  let c := refTrial s t r w L.1.2.2.1
  let d := fun x => refTrial s t r x L.1.2.2.2
  have hp : (𝔼 x, 𝔼 R, flag (∃ i, selected L.2 a b c (d x) i R)) ≤ 1/2^290 :=
    Finset.expect_le Finset.univ_nonempty fun x _ => selected_bound _ _ _ _ _
  have hq : (𝔼 x, 𝔼 R, flag (¬ exceptionalMask s t r x R ∧
      fullCancel L.2 a b c (d x) R)) ≤ 1/2^176 := by
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun R _ => unique_fourth s t r _ _ _ _ _ R
  have hh := add_le_add hp hq
  rw [← Finset.expect_add_distrib] at hh
  refine le_trans ?_ (hh.trans (by norm_num))
  apply Finset.expect_le_expect
  intro x _
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro R _
  apply flag_union
  rintro ⟨hn,he⟩
  exact (alternative L.2 a b c (d x) rfl rfl rfl R he).imp_right fun h => ⟨hn,h⟩

def anyOdd (x : Vector) (R : RingTape) := ∃ L, oddPath s t r u v w L x R

theorem any_odd_bound :
    (𝔼 x, 𝔼 R, flag (anyOdd s t r u v w x R)) ≤ 1/2^45 := by
  let P := fun L x R => ¬ exceptionalMask s t r x R ∧ oddPath s t r u v w L x R
  refine le_trans (b := 𝔼 x, 𝔼 R, (flag (exceptionalMask s t r x R) +
    ∑ L, flag (P L x R))) ?_ ?_
  · apply Finset.expect_le_expect
    intro x _
    apply Finset.expect_le_expect
    intro R _
    refine le_trans ?_ (add_le_add_right (union_flags (fun L => P L x R)) _)
    apply flag_union
    rintro ⟨L,hL⟩
    exact or_iff_not_imp_left.mpr fun h => ⟨L,h,hL⟩
  simp only [Finset.expect_add_distrib, Finset.expect_sum_comm]
  refine (add_le_add (exceptional_bound s t r) (Finset.sum_le_sum
    fun L _ => odd_path_bound s t r u v w L)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  norm_num [Menu,Choice,Fintype.card_prod]

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
