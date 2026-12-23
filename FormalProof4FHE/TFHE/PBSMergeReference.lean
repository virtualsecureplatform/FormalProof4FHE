module
public import FormalProof4FHE.TFHE.PBSMergeIdle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
set_option exponentiation.threshold 8192
variable (rows : RowLaws stock) (t : Twiddles)

theorem quiet (k : Secret) :
    (𝔼 z, (History.law rows).real {w | silent t z (k,w)}) ≤ 1/2^2075 := by
  have he (z : Frame) : (History.law rows).real {w | silent t z (k,w)} =
      𝔼 R, (rowDist rows).real {r | ¬active (follow t z k R r)} := by
    rw [History.law,Coupled.mean_left (dist rows) (fun R p => silent t z (k,R,p))]
    exact Finset.expect_congr rfl fun R _ =>
      Transport.marginal (uniform SwitchMasks) (rowDist rows) (fun r => ¬active (follow t z k R r))
  simp only [he]
  have hx := Coupled.avg_flag (rowDist rows)
    (fun q : RingTape × Frame => fun r => ¬active (follow t q.2 k q.1 r))
      (show (0:ℝ) ≤ 1/2^2075 by positivity)
      (by intro r;rw [← Finset.univ_product_univ,Finset.expect_product];exact idle t k r)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at hx
  exact hx

theorem quiet_keys :
    (𝔼 z, (keys rows).real (Set.ofPred (silent t z))) ≤ 1/2^2075 := by
  have he (z : Frame) : (keys rows).real (Set.ofPred (silent t z)) =
      𝔼 k, (History.law rows).real {w | silent t z (k,w)} :=
    Coupled.mean_left _ (fun k w => silent t z (k,w))
  simp only [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun k _ => quiet rows t k

def bill (d : ℕ) := 1/2^2075 + base d

theorem reference_bound (i : Bool) {d : ℕ} (hd : 42 ≤ d) :
    (𝔼 z, (keys rows).real (Set.ofPred (alert t z i d))) ≤ bill d := by
  refine (Finset.expect_le_expect fun z _ => active_bound rows t z i d hd).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (quiet_keys rows t) _
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
