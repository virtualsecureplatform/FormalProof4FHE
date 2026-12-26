module
public import FormalProof4FHE.TFHE.PBSParityCut
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (pairs count computed estimate)
set_option exponentiation.threshold 4096

theorem fewer (bs : List Op) (h : bs ≠ []) : Hybrid.count bs [] < bs.length := by
  cases bs with
  | nil => exact (h rfl).elim
  | cons o bs =>
    simpa [Hybrid.count,computed] using Nat.lt_succ_of_le (Hybrid.count_le bs [o])

theorem strict (os : List Op) (h : os ≠ []) : pairs os < os.length := by
  simpa [pairs] using fewer os.reverse (by simpa using h)

theorem credit {p q : ℕ} (hpq : p ≤ q) (os : List Op) (h : os ≠ []) :
    estimate p q (pairs os) os.length + (1/2^p-1/2^q) ≤ os.length * (1/2^p) := by
  have he : (1:ℝ)/2^q ≤ 1/2^p := by gcongr;norm_num
  have ht : (pairs os:ℝ)+1 ≤ os.length := by exact_mod_cast (Nat.succ_le_of_lt (strict os h))
  have hh := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr he)
  unfold estimate
  linarith only [hh]

theorem no_pairs (g : ℕ) : pairs (chain g) = 0 := by
  have he (ps : List Op) : Hybrid.count (chain g) ps = 0 := by
    induction g generalizing ps with
    | zero => rfl
    | succ g ih => simp only [chain_step,Hybrid.count,ne_eq,not_true_eq_false,and_false,
        ite_false,ih,zero_add]
  rw [pairs,chain,List.reverse_replicate]
  exact he []
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
