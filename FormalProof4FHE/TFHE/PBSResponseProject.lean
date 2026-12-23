module
public import FormalProof4FHE.TFHE.PBSResponseWeight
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

def reached (j : ℕ) (y : Frame) (W : SwitchMasks) :=
  Window.visits t d j (attach k W) y

def future (j : ℕ) (y : Frame) := 𝔼 W, reached t d k j y W

/-- Signed covariance between a safe one-step response and the
future under the same table, with all other key material held fixed. -/
def bias (j : ℕ) :=
  𝔼 W, let y := successor t k z W
       flag (keep t d k z y) * (reached t d k j y W - future t d k j y)

def onFiber (j : ℕ) (u : Vector) (y : Frame) :=
  𝔼 V, reached t d k j y (conditioned k (query t k z) u V)

theorem project (j : ℕ) :
    bias t d k z j =
      𝔼 u, let y := target k (query t k z) u
           flag (keep t d k z y) * (onFiber t d k z j u y - future t d k j y) := by
  by_cases h : active (query t k z)
  · have he := integrate t k (query t k z) h (fun y W =>
      flag (keep t d k z y) * (reached t d k j y W - future t d k j y))
    simp only [← Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const] at he
    exact he
  simp only [bias,keep,h,false_and,flag_false not_false,zero_mul,Fintype.expect_const]

theorem independent (j : ℕ)
    (hc : ∀ u, let y := target k (query t k z) u
               keep t d k z y → onFiber t d k z j u y = future t d k j y) :
    bias t d k z j = 0 := by
  rw [project]
  refine Finset.expect_eq_zero fun u _ => ?_
  by_cases h : keep t d k z (target k (query t k z) u)
  · simp only [hc u h,sub_self,mul_zero]
  simp only [flag_false h,zero_mul]
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
