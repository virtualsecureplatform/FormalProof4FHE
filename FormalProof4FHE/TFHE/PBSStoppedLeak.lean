module
public import FormalProof4FHE.TFHE.PBSStoppedScore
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

def exposed (W : SwitchMasks) :=
  Hybrid.keep t d k v f o W ∧ bad t d k v f o tail (Hybrid.frame t k f o W) W

theorem exposed_le (W : SwitchMasks) (h : exposed t d k v f o tail W) :
    Hybrid.keep t d k v f o W ∧
    Hybrid.fails t d k (Hybrid.update v o) (Hybrid.step t k f o W) tail W ∧
    ¬pivot (Hybrid.query f o) (future t d k v f o tail (Hybrid.frame t k f o W) W) :=
  ⟨h.1,h.2⟩

theorem rate :
    Hybrid.bias t d k v f o tail ≤ 𝔼 W, flag (exposed t d k v f o tail W) := by
  have he (W : SwitchMasks) :
      flag (exposed t d k v f o tail W) =
      flag (accepts t d k v f o (Hybrid.frame t k f o W)) *
        flag (bad t d k v f o tail (Hybrid.frame t k f o W) W) := both _ _
  simp only [he]
  rw [focus,diagonal (Hybrid.frame t k f o) (fun y W =>
    flag (accepts t d k v f o y) * flag (bad t d k v f o tail y W))]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [←only_blocked,Finset.mul_expect]
  refine Finset.expect_le_expect fun W _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Finset.expect_nonneg fun _ _ => flag_nonneg _))
    (flag_nonneg _)) (flag_nonneg _)

theorem safe (h : ∀ W, ¬exposed t d k v f o tail W) :
    Hybrid.bias t d k v f o tail ≤ 0 :=
  (rate t d k v f o tail).trans (Finset.expect_le Finset.univ_nonempty fun W _ =>
    (flag_false (h W)).le)
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
