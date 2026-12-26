module
public import FormalProof4FHE.TFHE.PBSLayerLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (r : RowWords)

def output (u : Vector) (i : Fin 2048) (R : RingTape) :=
  extractCipher ((refTrial s t r u i).state R stock.n)

def parent (u v : Vector) (i j : Fin 2048) (R : RingTape) :=
  Native.combine .nand (output s t r u i R) (output s t r v j R)

variable (i j : Fin 2048) (v : Vector)
theorem pair_angles (u : Vector) (hs : ¬ still u) (hm : ¬ alignedLate u v) :
    (𝔼 R, flag (¬ active (parent s t r u v i j R))) ≤ 1/2^69 := by
  obtain ⟨g,hg⟩ := not_forall.mp hs
  obtain ⟨l,hl⟩ := not_forall.mp hm
  let p := refTrial s t r u i
  let q := refTrial s t r v j
  have hp : p.addr.mask = lift u := pilot_mask s u i _
  have hq : q.addr.mask = lift v := pilot_mask s v j _
  apply fixed_bound p q rfl
  right
  refine ⟨pos true l,?_,?_⟩
  · refine ⟨pos false g,?_,initial_live _ _ ?_⟩
    · simp [pos]; omega
    rw [angle,hp]
    exact hg
  rw [mismatch,angle,angle,hp,hq]
  exact hl

theorem inactive_pair :
    (𝔼 u, 𝔼 R, flag (¬ active (parent s t r u v i j R))) ≤ 2050/2^80 := by
  refine le_trans (b := 𝔼 u, (flag (still u) + flag (alignedLate u v) + 1/2^69)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    by_cases h : still u ∨ alignedLate u v
    · refine le_trans ?_ (le_add_of_nonneg_right (by norm_num))
      refine le_trans ?_ (flag_union (p := still u ∨ alignedLate u v) id)
      rw [flag_true h]
      apply Finset.expect_le Finset.univ_nonempty
      intro R _
      unfold flag
      split <;> norm_num
    exact (pair_angles s t r i j v u (not_or.mp h).1 (not_or.mp h).2).trans
      (le_add_of_nonneg_left (add_nonneg (flag_nonneg _) (flag_nonneg _)))
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left (add_le_add still_bound (aligned_late_bound v)) _).trans (by norm_num)



theorem repeated_angle :
    (𝔼 u, 𝔼 R, flag (¬ active (Double.result s t r u j R))) ≤ 2050/2^80 := by
  refine le_trans (b := 𝔼 u, (flag (still u) + 1/2^69)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    by_cases h : still u
    · rw [flag_true h]
      apply Finset.expect_le Finset.univ_nonempty
      intro R _
      unfold flag
      split <;> norm_num
    let p := refTrial s t r u j
    rw [flag_false h,zero_add]
    exact fixed_bound p p rfl (Or.inl ⟨rfl,active_start s t r u j h⟩)
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left still_bound _).trans (by norm_num)

theorem pair_vector (z : PairIndex) :
    (𝔼 y : Vector × Vector, 𝔼 R, flag (¬ active (parent s t r y.1 y.2 z.1 z.2 R))) ≤
      2050/2^80 := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ => inactive_pair _ _ _ _ _ _

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
