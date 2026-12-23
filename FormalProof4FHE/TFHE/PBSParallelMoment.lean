module
public import FormalProof4FHE.TFHE.PBSParallelTie
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState representative)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k
open Basin (Bins price)
variable (a b : Frame)

def admitted (q : Key) := retained t q.1 q.2.2.2 q.2.1
def double (q : Key) (z : Frame) := advanceState t q (advanceState t q z)
def hit (q : Key) := Merge.together (admitted t q) (double t q)
def cap : ℝ := 1/2^6897 + 1/2^6900

theorem row_cost (c : Frame × Frame) :
    (𝔼 A, 𝔼 V, flag (hit t (k,A,V,r) c)) ≤
      1/2^6897 + 𝔼 A, 𝔼 V, flag (tied t k r A c.1 c.2 V) := by
  let f := fun z A => follow t z k A r
  refine le_trans ?_ (add_le_add (TwoStep.distinct t k r (f c.1) (f c.2)) le_rfl)
  rw [←Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun V _ => flag_union fun h => ?_
  have he := TwoStep.collision t k r A V c.1 c.2 h.2.2
  by_cases hp : multiple (f c.1 A) (f c.2 A)
  · exact Or.inr ⟨h.1,h.2.1,hp,he⟩
  exact Or.inl ⟨⟨h.1.1,h.2.1.1,hp⟩,he⟩

theorem row_bound :
    (𝔼 c, 𝔼 A, 𝔼 V, flag (hit t (k,A,V,r) c)) ≤ cap := by
  refine le_trans (Finset.expect_le_expect fun c _ => row_cost t k r c) ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const,
    ← Finset.univ_product_univ,Finset.expect_product]
  exact add_le_add le_rfl (across t k r)
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
