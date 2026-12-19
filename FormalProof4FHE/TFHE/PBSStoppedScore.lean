module
public import FormalProof4FHE.TFHE.PBSStoppedCount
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

def bad (W : SwitchMasks) := blocked (Hybrid.query f o) (T W)

theorem integer :
    restricted t d k v f o tail y =
      (excess (bad t d k v f o tail y) (now t k f o y):ℝ) / (Fintype.card SwitchMasks:ℝ)^2 :=
  (only_blocked t d k v f o tail y).symm.trans (cross _ _)

open Classical in
def score : ℤ :=
  ∑ z : Frame, if accepts t d k v f o z then
    excess (bad t d k v f o tail z) (now t k f o z) else 0

theorem score_eq :
    Hybrid.bias t d k v f o tail =
      (score t d k v f o tail : ℝ) / (Fintype.card SwitchMasks:ℝ)^2 := by
  rw [focus,score,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : accepts t d k v f o z
  · rw [flag_true h,one_mul,ite_eq_left h,integer]
  rw [flag_false h,zero_mul,ite_eq_right h,Int.cast_zero,zero_div]

theorem nonpositive (h : score t d k v f o tail ≤ 0) :
    Hybrid.bias t d k v f o tail ≤ 0 := by
  rw [score_eq]
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
