module
public import FormalProof4FHE.TFHE.PBSMosaicStamp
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
open Merge (representative Frame)
open Basin (Bins)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i j : Fin 2048)

def risk : ℝ := (151/100)/2^6930
def sparse {α : Type} [Fintype α] (f : α → RingTape → Stamp) :=
  (𝔼 u, 𝔼 v, 𝔼 R, flag (fits 4351 (f u R - f v R))) ≤ risk

theorem vectors (a : Vector → Vector) :
    sparse (fun u R => stamp s t r i u R + put (a u)) := by
  unfold sparse
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun v _ => ?_
  refine le_trans (Finset.expect_le_expect fun u _ => compare s t r i i u v (a u) (a v)) ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add (Coincide.identical_mean s t r i i v) le_rfl).trans (by norm_num [risk])

theorem pair (a b : Bins → Vector) :
    (𝔼 v, 𝔼 u, 𝔼 R, flag (fits 4351 (stamp s t r i (representative u) R + put (a u) -
      (stamp s t r j (representative v) R + put (b v))))) ≤ risk := by
  refine le_trans (Finset.expect_le_expect fun v _ =>
    Finset.expect_le_expect fun u _ =>
      compare s t r i j (representative u) (representative v) (a u) (b v)) ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  refine (add_le_add (Finset.expect_le_expect fun v _ => Basin.identical_average s t r i j v)
    le_rfl).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add (add_le_add Basin.average le_rfl) le_rfl).trans (by norm_num [risk])

theorem bins (a : Bins → Vector) :
    sparse (fun u R => stamp s t r i (representative u) R + put (a u)) := by
  unfold sparse
  rw [Finset.expect_comm]
  exact pair s t r i i a a

theorem frames (a : Frame → Vector) :
    sparse (fun z : Frame => fun R => stamp s t r z.1 (representative z.2) R + put (a z)) := by
  simp only [sparse,← Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_le Finset.univ_nonempty fun k _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun l _ => ?_
  rw [Finset.expect_comm]
  exact pair s t r k l (fun u => a (k,u)) (fun v => a (l,v))
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
