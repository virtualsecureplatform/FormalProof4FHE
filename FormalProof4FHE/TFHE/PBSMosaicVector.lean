module
public import FormalProof4FHE.TFHE.PBSMosaicKernel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000

def feature (x z : Stamp) :=
  flag (z.1 = x.1) * ∏ i, pulse (z.2 i - x.2 i)

def kernel (x y : Stamp) := ∑ z, feature x z * feature y z

theorem vector_product (x y : Vector) :
    (∑ z : Vector, (∏ i, pulse (z i - x i)) * ∏ i, pulse (z i - y i)) =
      ∏ i, dot (x i) (y i) := by
  simp only [← Finset.prod_mul_distrib,dot,Fintype.prod_sum]

theorem compute (x y : Stamp) :
    kernel x y = flag (x.1 = y.1) * ∏ i, dot (x.2 i) (y.2 i) := by
  unfold kernel
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ x.1)]
  · rw [←vector_product,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [feature,flag_true trivial,one_mul]
    ring
  · intro b _ hb
    simp [feature,flag_false hb]

theorem shift (x y a : Stamp) : kernel (x+a) (y+a) = kernel x y := by
  have he (u v : Stamp) : feature (u+a) (v+a) = feature u v := by
    simp only [feature,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_right_cancel_iff,
      add_sub_add_right_eq_sub]
  unfold kernel
  rw [←Equiv.sum_comp (Equiv.addRight a) (fun z => feature (x+a) z * feature (y+a) z)]
  simp only [Equiv.coe_addRight,he]
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
