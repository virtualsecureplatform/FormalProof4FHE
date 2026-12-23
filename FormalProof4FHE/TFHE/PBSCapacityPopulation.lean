module
public import FormalProof4FHE.TFHE.PBSCapacitySize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

theorem size_mul {A B : Type} [Fintype A] [Fintype B] {k l : ℕ}
    (h : Fintype.card A ≤ 2^k) (g : Fintype.card B ≤ 2^l) :
    Fintype.card (A × B) ≤ 2^(k+l) := by
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul h g

theorem batch_size (n : ℕ) : Fintype.card (Batch n) ≤ 2^(303417034 + 32800*n) := by
  have hh := size_mul secret_size (size_mul (input_size n).le
    (size_mul ring_size.le (size_mul table_size.le row_size.le)))
  rw [show 1418+(32800*n+(123863040+(55601280+123951296)))=303417034+32800*n by ring] at hh
  exact hh

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
