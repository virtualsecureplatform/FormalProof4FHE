module
public import FormalProof4FHE.TFHE.PBSPolarSum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Frame Key maskOf)
variable (s : Setup stock)

theorem relation {u v : Vector} (he : Transport.angles u = Transport.angles v) :
    (rank s u:ℤ) - rank s v = 2 * (dot s u - dot s v) - (residue u - residue v) := by
  simp only [rank,Peak.total,Nat.cast_sum,dot,residue,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact scalar (s.key i) (u i) (v i) (congrArg Fin.val (congrFun he i))
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
