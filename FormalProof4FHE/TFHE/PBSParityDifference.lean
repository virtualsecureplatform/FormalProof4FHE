module
public import FormalProof4FHE.TFHE.PBSParityAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
open Stopped (future Outcome groups defect)
open Merge (Frame)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
variable (o : Op) (tail : List Op)

variable (P : Frame → Outcome → ℝ)

def drift :=
  𝔼 W, let y := Hybrid.frame t k f o W
       P y (future t d k v f o tail y W) -
       𝔼 V, P y (future t d k v f o tail y V)

theorem expand :
    drift t d k v f o tail P =
      ∑ y, ∑ r ∈ groups (future t d k v f o tail y),
        P y r * defect t d k v f o tail y r := by
  unfold drift
  rw [Stopped.diagonal (Hybrid.frame t k f o) (fun y W =>
    P y (future t d k v f o tail y W) - 𝔼 V, P y (future t d k v f o tail y V))]
  exact Finset.sum_congr rfl fun y _ => Stopped.covariance
    (future t d k v f o tail y) (P y) (Stopped.now t k f o y)

def trim (y : Frame) (r : Outcome) := flag (¬Stopped.pivot (Hybrid.query f o) r) * P y r

theorem cancel_free (h : active (Hybrid.query f o)) :
    drift t d k v f o tail P = drift t d k v f o tail (trim f o P) := by
  rw [expand,expand]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hp : Stopped.pivot (Hybrid.query f o) r
  · rw [Stopped.cancel t d k v f o tail y r h hp,mul_zero,mul_zero]
  rw [trim,flag_true hp,one_mul]

theorem complement :
    drift t d k v f o tail (fun y r => 1-P y r) = -drift t d k v f o tail P := by
  unfold drift
  simp only [Finset.expect_sub_distrib,Fintype.expect_const,sub_sub_sub_cancel_left,neg_sub]
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
