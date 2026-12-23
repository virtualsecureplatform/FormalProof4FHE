module
public import FormalProof4FHE.TFHE.PBSHybridPicked
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

theorem cost (os : List Op) (o : Op) (tail : List Op) (x : Base n) :
    costAt t d x.1 (source bits) (input bits x) os o tail ≤
      flag (excluded os o x) + multiplier os o * 𝔼 z, 𝔼 y, test t d bits os o z y x := by
  refine (support t d x.1 (source bits) (input bits x) os
    (local_le t d bits os o tail x)).trans ?_
  rw [add]
  refine add_le_add (constant _ _ _ _ _ _ _ (flag_nonneg _)) ?_
  exact reference t d _ _ _ os o (chance t d x.1 bits os o)
    (fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem payment_bound (os : List Op) (o : Op) (tail : List Op) :
    payment t d bits rows os o tail ≤
      initial + multiplier os o * average t d bits rows os o := by
  refine (mean_le rows (cost t d bits os o tail)).trans ?_
  rw [mean_add,mean_mul,average_eq]
  exact add_le_add (guard_cost _ _ _ _) le_rfl

theorem payment_nonneg (os : List Op) (o : Op) (tail : List Op) :
    0 ≤ payment t d bits rows os o tail := by
  unfold payment mean
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg measureReal_nonneg (pay_nonneg _ _ _ _ _ _ _ _)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
