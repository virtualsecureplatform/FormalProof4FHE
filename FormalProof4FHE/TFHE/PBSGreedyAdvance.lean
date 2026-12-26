module
public import FormalProof4FHE.TFHE.PBSGreedyFed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Hybrid.Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

open Sparse (issued)
variable {n : ℕ} (C : (Fin n → Vector) → Fin n → Cipher)
variable (l j : Fin n)
set_option exponentiation.threshold 18000

theorem step (h : cool σ t T R) (hv : Sparse.fed t k C l j) :
    (𝔼 u, tally (C u) (j.val+1)) ≤ (𝔼 u, tally (C u) j.val) * charge j.val := by
  rw [Sparse.average_one _ l,Finset.expect_mul]
  refine Finset.expect_le_expect fun u _ => ?_
  have he (v) : tally (C (Function.update u l v)) j.val = tally (C u) j.val := by
    obtain ⟨_,_,_,ha⟩ := hv u
    exact stable _ _ j.isLt.le (ha v).2
  have ht (v) : tally (C (Function.update u l v)) (j.val+1) =
      tally (C u) j.val * factor (C (Function.update u l v)) j := by
    rw [tally,dite_eq_left j.isLt,he]
  simp only [ht,←Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (rate t k C l j h hv u) (positive _ _)

theorem advance (h : cool σ t T R) (hl : Fiber.linked bs.reverse) (j : Fin bs.length) :
    (𝔼 u, tally (issued t k f bs u) (j.val+1)) ≤
      (𝔼 u, tally (issued t k f bs u) j.val) * charge j.val := by
  by_cases hz : j.val = 0
  · have he (cs : Fin bs.length → Cipher) : tally cs (j.val+1) = 1 := by
      rw [tally,dite_eq_left j.isLt]
      have ht : ¬stalled cs j := fun hu => hu.1 hz
      rw [factor,flag_false ht,hz,tally]
      norm_num
    simp only [he]
    simp only [hz,tally,Fintype.expect_const,one_mul,charge]
    exact le_add_of_nonneg_right (by unfold slack;positivity : 0 ≤ (3/2:ℝ) * slack 0)
  let i : Fin bs.length := ⟨j.val - 1,by omega⟩
  exact step t k _ i j h
    (Sparse.fed_linked t k f bs hl i j (Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)))
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
