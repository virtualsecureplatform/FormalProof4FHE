module
public import FormalProof4FHE.TFHE.PBSBasinAligned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
set_option exponentiation.threshold 8192
open Merge (representative)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i j : Fin 2048) (v : Vector)
theorem parity :
    (𝔼 u : Bins, 𝔼 R, flag (Fiber.matchEvent
      (refTrial s t r (representative u) i) (refTrial s t r v j) true R)) ≤ 1/2^918 := by
  let F := fun z : Bins => Fiber.aligned false 0 (representative z)
  let G := fun z : Bins => Fiber.aligned true (fun k => nearest (v k).val 5) (representative z)
  refine le_trans (b := 𝔼 u, (flag (F u) + flag (G u) + 1/2^969)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    by_cases h : F u ∨ G u
    · refine le_trans ?_ (le_add_of_nonneg_right (by norm_num))
      refine le_trans ?_ (flag_union (p := F u ∨ G u) id)
      rw [flag_true h]
      apply Finset.expect_le Finset.univ_nonempty
      intro R _
      unfold flag
      split <;> norm_num
    exact (Fiber.fixed_angles s t r i j v true (representative u)
      (not_or.mp h).1 (not_or.mp h).2).trans
        (le_add_of_nonneg_left (add_nonneg (flag_nonneg _) (flag_nonneg _)))
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left (add_le_add (aligned false 0)
    (aligned true (fun k => nearest (v k).val 5))) _).trans (by norm_num)
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
