module
public import FormalProof4FHE.TFHE.PBSResponseIdentity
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

def unpaid (i j : ℕ) :=
  mean rows fun k => ∑ z, mass rows t b d k i z * future t d k j z

def localCost (i j : ℕ) :=
  mean rows fun k => ∑ z, mass rows t b d k i z * charge t d k z j

def correction (i j : ℕ) :=
  mean rows fun k => ∑ z, mass rows t b d k i z * bias t d k z j

theorem trade (i j : ℕ) :
    unpaid rows t b d i (j+1) =
      localCost rows t b d i j + correction rows t b d i j + unpaid rows t b d (i+1) j := by
  unfold unpaid localCost correction
  rw [←mean_add,←mean_add]
  apply congrArg (mean rows)
  funext k
  simp only [recursion,mul_add,Finset.sum_add_distrib,mass]
  rw [adjoint]

theorem empty (i : ℕ) : unpaid rows t b d i 0 = 0 := by
  simp only [unpaid,mean,future,reached,Window.visits,Backward.danger,Backward.reach,
    flag_false not_false,Fintype.expect_const,mul_zero,Finset.sum_const_zero]

def accumulated (v : ℕ → ℕ → ℝ) (i n : ℕ) := ∑ j ∈ Finset.range n, v (i+j) (n-1-j)

theorem accumulate (v : ℕ → ℕ → ℝ) (i n : ℕ) :
    accumulated v i (n+1) = v i n + accumulated v (i+1) n := by
  unfold accumulated
  rw [Finset.sum_range_succ',add_comm,Nat.add_zero,Nat.add_sub_cancel,Nat.sub_zero]
  exact congrArg (v i n + ·) (Finset.sum_congr rfl fun j _ => by
    rw [show i+(j+1) = i+1+j by omega,show n-(j+1) = n-1-j by omega])

theorem expand (i n : ℕ) :
    unpaid rows t b d i n =
      accumulated (localCost rows t b d) i n + accumulated (correction rows t b d) i n := by
  induction n generalizing i with
  | zero => simp [empty,accumulated]
  | succ n ih =>
    rw [trade,ih,accumulate,accumulate]
    abel
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
