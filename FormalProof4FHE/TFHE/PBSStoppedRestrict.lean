module
public import FormalProof4FHE.TFHE.PBSStoppedCancel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stopped
open Triple.Dormant Hybrid
open Merge (Frame)
open Hybrid (Bits Registers)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
variable (o : Op) (tail : List Op)
variable (y : Frame) (r : Outcome)
local notation "T" => future t d k v f o tail y

def blocked (c : Cipher) (r : Outcome) := r.2 ∧ ¬pivot c r

def restricted :=
  ∑ r' ∈ groups T, flag (blocked (Hybrid.query f o) r') * defect t d k v f o tail y r'

theorem prune (ha : active (Hybrid.query f o)) :
    signed t d k v f o tail y = restricted t d k v f o tail y := by
  refine Finset.sum_congr rfl fun r' _ => ?_
  by_cases hp : pivot (Hybrid.query f o) r'
  · rw [cancel t d k v f o tail y r' ha hp,mul_zero,mul_zero]
  simp only [blocked,hp,not_false_eq_true,and_true]

theorem focus :
    Hybrid.bias t d k v f o tail =
    ∑ z, flag (accepts t d k v f o z) * restricted t d k v f o tail z := by
  rw [expansion]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases ha : active (Hybrid.query f o)
  · rw [prune t d k v f o tail z ha]
  rw [flag_false (show ¬ accepts t d k v f o z from fun h => ha h.1),zero_mul,zero_mul]

theorem only_blocked :
    (𝔼 W, flag (now t k f o y W) * (flag (blocked (Hybrid.query f o) (T W)) -
      𝔼 V, flag (blocked (Hybrid.query f o) (T V)))) = restricted t d k v f o tail y :=
  covariance T (fun r => flag (blocked (Hybrid.query f o) r)) (now t k f o y)
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
