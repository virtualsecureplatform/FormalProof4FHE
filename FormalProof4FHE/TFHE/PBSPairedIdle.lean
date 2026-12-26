module
public import FormalProof4FHE.TFHE.PBSPairedSilent
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
set_option exponentiation.threshold 8192
open Merge (Frame keys)
variable (rows : RowLaws stock) (t : Twiddles) (y : Frame)

theorem idle (k : Secret) (r : RowWords) :
    (𝔼 R, 𝔼 a : Frame, flag (silent t a y (k,R,0,r))) ≤ 1/2^2075 := by
  rw [Finset.expect_comm,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro c _
  rw [Finset.expect_comm]
  exact idle_cell t k r c y

theorem quiet (k : Secret) :
    (𝔼 z, (History.law rows).real {w | silent t z y (k,w)}) ≤ 1/2^2075 := by
  have he (z : Frame) : (History.law rows).real {w | silent t z y (k,w)} =
      𝔼 R, (rowDist rows).real {r | silent t z y (k,R,0,r)} := by
    rw [History.law,Coupled.mean_left (dist rows) (fun R p => silent t z y (k,R,p))]
    exact Finset.expect_congr rfl fun R _ =>
      Transport.marginal (uniform SwitchMasks) (rowDist rows) (fun r => silent t z y (k,R,0,r))
  simp only [he]
  have hx := Coupled.avg_flag (rowDist rows)
    (fun q : RingTape × Frame => fun r => silent t q.2 y (k,q.1,0,r))
      (show (0:ℝ) ≤ 1/2^2075 by positivity)
      (by intro r;rw [← Finset.univ_product_univ,Finset.expect_product];exact idle t y k r)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at hx
  exact hx

theorem quiet_keys :
    (𝔼 z, (keys rows).real (Set.ofPred (silent t z y))) ≤ 1/2^2075 := by
  have he (z : Frame) : (keys rows).real (Set.ofPred (silent t z y)) =
      𝔼 k, (History.law rows).real {w | silent t z y (k,w)} :=
    Coupled.mean_left _ (fun k w => silent t z y (k,w))
  simp only [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun k _ => quiet rows t y k
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
