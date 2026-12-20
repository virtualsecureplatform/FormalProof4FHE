module
public import FormalProof4FHE.TFHE.PBSAngleCountList
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Folded (selection selected by_table price)
open Signed (blocked interrupted obstructed)
set_option exponentiation.threshold 8192
section
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
  (os : List Op) (p o : Op) (r : RowWords)

theorem blocked_average (h : readsLast o) :
    (𝔼 R, 𝔼 W, flag (blocked s t input os p o (R,W,r))) ≤ (discount:ℝ) * price (os.length+1) := by
  refine le_trans (Finset.expect_le_expect fun R _ =>
    by_table s t input os p o r h R) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro W _
  exact mark_list s t r _ (Fiber.side s t input os o r W) (selection s t input os p r W)
    (Folded.positive _).le (Folded.capacity _)

end

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem block_bound (os : List Op) (p o : Op) (h : readsLast o) :
    (stockLaw rows (n+1)).real (Set.ofPred (obstructed bits t os p o)) ≤ (discount:ℝ) * price (os.length+1) := by
  apply Gates.average _ _ (mul_nonneg positive.le (Folded.positive _).le)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => obstructed bits t os p o (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (mul_nonneg positive.le (Folded.positive _).le)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact blocked_average (secret q) t (Circuit.inputs bits q (m,e)) os p o x h



end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
