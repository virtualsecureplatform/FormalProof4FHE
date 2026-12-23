module
public import FormalProof4FHE.TFHE.PBSThirdGap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

/-- Each good translation must avoid one of five possible shifts at
each coordinate. The excluded choice can depend on the fixed base. -/
theorem skip_bound (bad : Place → Fin 5) :
    (𝔼 y : Place → Fin 5, flag (∀ i, y i ≠ bad i)) ≤ 1/2^96 := by
  have ht (i : Place) : (𝔼 u : Fin 5, flag (u ≠ bad i)) = 4/5 := by
    have he (u : Fin 5) : flag (u ≠ bad i) = 1 - flag (u = bad i) := by
      by_cases h : u = bad i <;> simp [h,flag]
    rw [Fintype.expect_eq_sum_div_card]
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [Finset.sum_eq_single (bad i)]
    · norm_num
    · exact fun u _ hn => flag_false hn
    simp
  have hp (y : Place → Fin 5) :
      flag (∀ i, y i ≠ bad i) = ∏ i, flag (y i ≠ bad i) := by
    by_cases hy : ∀ i, y i ≠ bad i
    · simp [hy]
    rw [flag_false hy]
    obtain ⟨i,hi⟩ := not_forall.mp hy
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_false hi)).symm
  have h : (𝔼 y : Place → Fin 5, ∏ i, flag (y i ≠ bad i)) =
      ∏ i, 𝔼 u : Fin 5, flag (u ≠ bad i) := by
    simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,
      Fintype.prod_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
  simp only [hp,h,ht,Finset.prod_const,Finset.card_univ,Place,Fintype.card_fin]
  rw [show 300 = 150+150 by rfl,pow_add]
  norm_num

def forbidden (x : ℤ) : Fin 5 :=
  ⟨(((524288+104960-x)%1048576)/209920).toNat,by omega⟩

theorem forbidden_shift (x v δ : ℤ) (hδ : |δ| ≤ 34)
    (hv : v ≡ x + 128 * (1640 * (forbidden x).val) + δ [ZMOD 2^32]) :
    ¬ avoids 109000 v := by
  intro h
  let d := 104960 - (524288+104960-x)%1048576%209920 + δ
  have hd : |d| ≤ 109000 := by rw [abs_le] at hδ ⊢; unfold d; omega
  apply h d hd
  norm_num [Int.ModEq,forbidden,d] at hv ⊢
  omega

def grid (y : Place → Fin 5) : Poly :=
  fun j => 1640 * (y ⟨(j.val-1)%300,by omega⟩).val

theorem grid_at (y : Place → Fin 5) (i : Place) :
    grid y (index i) = 1640 * (y i).val := by
  have h : (⟨((index i).val-1)%300,by omega⟩ : Place) = i := by
    apply Fin.ext
    simp [index,Nat.mod_eq_of_lt i.isLt]
  rw [grid,h]

theorem grid_bound {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f) :
    (𝔼 a, flag (avoidsAll 109000 (f a))) ≤ 1/2^96 := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun y => hg (grid y)
  apply perm_bound _ e
  intro a
  refine le_trans ?_ (skip_bound (fun i => forbidden (g a (index i))))
  apply Finset.expect_le_expect
  intro y _
  apply monoFlag
  intro hy i hi
  obtain ⟨δ,hδ,hv⟩ := he y a (index i)
  rw [grid_at,hi] at hv
  exact forbidden_shift _ _ _ hδ hv (hy i)

theorem avoids_rewind {x y b : ℤ} (h : avoids b y) (hs : small 34 (y-x))
    {a : ℤ} (ha : a+34 ≤ b) : avoids a x := by
  obtain ⟨e,he,hm⟩ := hs
  rw [abs_le] at he
  intro d hd hx
  rw [abs_le] at hd
  apply h (d+e) (by rw [abs_le]; omega)
  norm_num [Int.ModEq] at hx hm ⊢
  omega

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
