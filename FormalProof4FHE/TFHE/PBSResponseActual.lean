module
public import FormalProof4FHE.TFHE.PBSResponseDiagonal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Fixed) (z : Frame)

theorem entry (n : ℕ) :
    unpaid rows t b d 0 n = Window.fromMass rows t b d 0 n := by
  rw [Window.weight_eq,sum_eq,unpaid]
  refine congrArg (mean rows) (funext fun k => ?_)
  simp only [mass,restricted,Finset.expect_sum_comm,← Finset.mul_expect]
  rfl

def shared (n : ℕ) := accumulated (correction rows t b d) 0 n

theorem exact_cost (hd : 42 ≤ d) (n : ℕ) :
    Window.risk rows t b d n = Window.risk rows t b d 0 +
      (accumulated (localCost rows t b d) 0 n + shared rows t b d n) := by
  rw [shared,←expand,entry,←Window.add rows t b hd,Nat.zero_add]

theorem local_nonneg (i j : ℕ) : 0 ≤ localCost rows t b d i j := by
  unfold localCost mean charge
  refine Finset.sum_nonneg fun k _ => mul_nonneg measureReal_nonneg ?_
  exact Finset.sum_nonneg fun z _ => mul_nonneg (positive rows t b d k i z)
    (Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem lower (hd : 42 ≤ d) (n : ℕ) :
    shared rows t b d n ≤ Window.price rows t b d n := by
  refine le_trans ?_ (Window.below rows t b hd n)
  rw [exact_cost rows t b d hd]
  exact le_add_of_nonneg_of_le (Window.nonnegative _ _ _ _ _)
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => local_nonneg _ _ _ _ _ _))
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
