module
public import FormalProof4FHE.TFHE.PBSHybridStack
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
variable (v : Bits) (f : Registers)

def risk (os : List Op) := 𝔼 W, flag (fails t d k v f os W)
def advance (o : Op) (p : Registers → ℝ) :=
  𝔼 W, flag (keep t d k v f o W) * p (step t k f o W)
def stop (o : Op) (tail : List Op) (W : SwitchMasks) :=
  ¬keep t d k v f o W ∧ fails t d k v f (tail ++ [o]) W
def charge (o : Op) (tail : List Op) := 𝔼 W, flag (stop t d k v f o tail W)

def deviation (o : Op) (tail : List Op) (y : Frame) (W : SwitchMasks) :=
  flag (fails t d k (update v o) (next t k f y) tail W) -
    risk t d k (update v o) (next t k f y) tail

def bias (o : Op) (tail : List Op) :=
  𝔼 W, flag (keep t d k v f o W) * deviation t d k v f o tail (frame t k f o W) W

theorem split_flag (o : Op) (tail : List Op) (W : SwitchMasks) :
    flag (fails t d k v f (tail ++ [o]) W) =
      flag (stop t d k v f o tail W) +
      flag (keep t d k v f o W) * deviation t d k v f o tail (frame t k f o W) W +
      flag (keep t d k v f o W) * risk t d k (update v o) (step t k f o W) tail := by
  by_cases h : keep t d k v f o W
  · have hr : right d k (update v o) (step t k f o W) 0 := h.2
    rw [flag_false (show ¬stop t d k v f o tail W from fun he => he.1 h),
      flag_true h,zero_add,one_mul,one_mul,split,or_iff_right (not_not.mpr hr)]
    unfold deviation step
    rw [sub_add_cancel]
  simp only [stop,h,not_false_eq_true,true_and,flag_false not_false,zero_mul,add_zero]

theorem balance (o : Op) (tail : List Op) :
    risk t d k v f (tail ++ [o]) =
      charge t d k v f o tail + bias t d k v f o tail +
        advance t d k v f o (fun g => risk t d k (update v o) g tail) := by
  rw [charge,bias,advance,← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun W _ => split_flag t d k v f o tail W
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
