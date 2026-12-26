module
public import FormalProof4FHE.TFHE.PBSNarrowCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Rectangle (alternating pair rect Code Choice reconstruct)
set_option exponentiation.threshold 60000

theorem positions_size : Fintype.card Places = 284612*(284612+1)*(2*284612+1)/3 :=
  Rectangle.exact_size 284612

theorem ticket_size : Fintype.card Ticket = 2^12608 * (2^12608 * 2^12608) := by
  rw [Fintype.card_prod,Fintype.card_prod,space_card]

theorem book_size :
    Fintype.card Book = (32^6*40 * (284612*(284612+1)*(2*284612+1)/3))^394 := by
  rw [Fintype.card_fun,Fintype.card_prod,Rectangle.codes,positions_size,
    Fintype.card_fin,show switched stock = 394 by rfl]

theorem count : (Fintype.card Book:ℝ) * (1 / (Fintype.card Ticket:ℝ)) ≤ 7/2^2724 := by
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  suffices hn : Fintype.card Book * 2^2724 ≤ 7 * Fintype.card Ticket by exact_mod_cast hn
  rw [book_size,ticket_size]
  decide +kernel

theorem uniform :
    (𝔼 u, 𝔼 v, 𝔼 w, flag (covered u v w)) ≤ 7/2^2724 := by
  have hu := Four.sum_bound
    (fun (t : Book) (a : Ticket) => allowed t a.1 a.2.1 a.2.2)
    (fun t => Five.unique_bound _ (unique t))
  simp only [← Finset.univ_product_univ,Finset.expect_product] at hu
  exact hu.trans count

def bill (u v : Space) := 𝔼 w, flag (covered u v w)

theorem nonneg (u v : Space) : 0 ≤ bill u v :=
  Finset.expect_nonneg (fun _ _ => flag_nonneg _)

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
