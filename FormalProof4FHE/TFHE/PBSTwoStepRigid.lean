module
public import FormalProof4FHE.TFHE.PBSTwoStepAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoStep
open Double Triple.Dormant Fiber Minor
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k
variable (X Y : RingTape → Cipher)

theorem trial (c : Choice) :
    (𝔼 u, 𝔼 v, 𝔼 A, flag (matchesAt t k r A (X A) (Y A) W c u v)) ≤ 1/2^6928 :=
  Mosaic.probes S t r c.1.1 c.1.2 (shift (Minor.value c.2.1))
    (fun v => -shift (Minor.value c.2.2) v)
    (fun A => goal k r A (X A) (Y A) W (Minor.value c.2.1) (Minor.value c.2.2))

/-- The two earlier requests can depend arbitrarily on the common ring tape.
For rank two, an exact later relation and coincidence of the next angle vectors
together are rare. Both switch responses use the original mask table. -/
theorem rank_two :
    (𝔼 A, 𝔼 V, flag (rankTwo (X A) (Y A) ∧ rigid t k r A (X A) (Y A) V)) ≤ (3/4)/2^6897 := by
  refine le_trans (Finset.expect_le_expect fun A _ => reduction t k r A (X A) (Y A)) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun V _ => ?_
  rw [Mosaic.swap]
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun c _ => trial t k r V X Y c).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  norm_num [Choice,Minor.Weight,Fintype.card_prod]
end Circuit.TwoStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
