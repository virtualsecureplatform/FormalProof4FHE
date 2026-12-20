module
public import FormalProof4FHE.TFHE.PBSPeakPower
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Peak
open Triple.Dormant
set_option exponentiation.threshold 10000

/-- Exact largest count of sums of 630 five-bit residues in a closed
interval of width 64. The extra degree 0 through 64 encodes the
distance below the upper endpoint. -/
def peak : ℕ :=
  let b := 2^3157
  (series b 65 * (series b 32)^630 / b^9797) % b

theorem largest (k : ℕ) : window 64 (count 630) k ≤ peak := by
  have he : window 64 (count 630) 9797 = peak :=
    compute (b := 2^3157) (by decide +kernel) 630 64 9797 (by decide +kernel)
  rw [←he]
  exact smooth 64 (mode 630) _ _ (by omega)

theorem numeric : peak * 2786 ≤ 311 * 32^630 := by decide +kernel

theorem interval (k : ℕ) :
    (Finset.univ.filter fun v : Box 630 => total v ≤ k ∧ k ≤ total v + 64).card ≤ peak := by
  refine le_trans ?_ (largest k)
  rw [window_count,Fintype.sum_prod_type,Finset.sum_comm]
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  split
  next h =>
    let i : Fin (64+1) := ⟨k-total v,by omega⟩
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j : Fin (64+1) => if j.val + total v = k then 1 else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [ite_eq_left (show i.val + total v = k from Nat.sub_add_cancel h.1)]
  exact Nat.zero_le _
end Circuit.Peak
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
