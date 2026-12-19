module
public import FormalProof4FHE.TFHE.PBSBasinPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
set_option exponentiation.threshold 18000
open Merge (Frame Key advanceState representative)
variable (t : Twiddles)
def collide (k : Key) (a : Frame × Frame) := advanceState t k a.1 = advanceState t k a.2

theorem observed (k : Key) (i j : Fin 2048) (u v : Bins) (h : collide t k ((i,u),(j,v))) :
    meets (secret k.1) k.2.2.2 t i j (representative v) (representative u) k.2.1 k.2.2.1 := by
  unfold collide at h
  exact congrArg Prod.snd h

abbrev SamplePair := (Frame × Frame) × RingTape × SwitchMasks

theorem for_rows (k : Secret) (r : RowWords) :
    (𝔼 a : SamplePair, flag (collide t (k,a.2.1,a.2.2,r) a.1)) ≤ cap := by
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_le Finset.univ_nonempty fun i _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun j _ => ?_
  rw [Finset.expect_comm]
  refine le_trans ?_ (pair (secret k) r t i j)
  exact Finset.expect_le_expect fun v _ => Finset.expect_le_expect fun u _ =>
    Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun W _ =>
      monoFlag (observed t (k,R,W,r) i j u v)
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
