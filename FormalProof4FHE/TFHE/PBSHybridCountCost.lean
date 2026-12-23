module
public import FormalProof4FHE.TFHE.PBSHybridTable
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
variable {p q : ℕ}
local notation "P" => stockLaw rows (n+1)

def count : List Op → List Op → ℕ
  | [], _ => 0
  | o::bs, os => (if computed os o ∧ o.1 ≠ o.2 then 1 else 0) + count bs (o::os)

def pairs (os : List Op) := count os.reverse []

theorem count_le (bs os : List Op) : count bs os ≤ bs.length := by
  induction bs generalizing os with
  | nil => exact le_rfl
  | cons o bs ih =>
    rw [count,List.length_cons,add_comm]
    exact Nat.add_le_add (ih _) (by split <;> decide)

theorem pairs_le (os : List Op) : pairs os ≤ os.length := by
  simpa only [pairs,List.length_reverse] using count_le os.reverse []

def estimate (p q : ℕ) (j g : ℕ) : ℝ :=
  j * (1/2^p) + ((g:ℝ)-j) * (1/2^q)

theorem charge_bound (H : Budget d p q) (bs os : List Op) :
    0 ≤ accumulate (payment t d bits rows) bs os ∧
    accumulate (payment t d bits rows) bs os ≤ estimate p q (count bs os) bs.length := by
  induction bs generalizing os with
  | nil => norm_num [accumulate,estimate,count]
  | cons o bs ih =>
    rw [accumulate]
    have he := (payment_bound t d bits rows os o bs.reverse).trans (H.enough t bits rows os o)
    refine ⟨add_nonneg (payment_nonneg _ _ _ _ _ _ _) (ih (o::os)).1,
      (add_le_add he (ih (o::os)).2).trans_eq ?_⟩
    rw [count,List.length_cons]
    split <;> simp only [estimate,Nat.cast_add,Nat.cast_one,Nat.cast_zero] <;> ring

theorem estimate_le (h : p ≤ q) (j g : ℕ) (hj : j ≤ g) :
    estimate p q j g ≤ g * (1/2^p) := by
  have hs : (1:ℝ)/2^q ≤ 1/2^p := by gcongr;norm_num
  have he := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hj))
  unfold estimate
  exact (add_le_add le_rfl he).trans_eq (by ring)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
