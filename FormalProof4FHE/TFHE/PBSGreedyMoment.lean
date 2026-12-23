module
public import FormalProof4FHE.TFHE.PBSGreedyPrice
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

local notation "G" => bs.length
local notation "X" => issued t k f bs

theorem moment (h : cool σ t T R) (hl : Fiber.linked bs.reverse)
    (m : ℕ) (hm : m ≤ G) : (𝔼 u, tally (X u) m) ≤ allowance m := by
  induction m with
  | zero => simpa only [tally,Fintype.expect_const] using start
  | succ m ih =>
    exact (advance t k f bs h hl ⟨m,hm⟩).trans
      ((mul_le_mul_of_nonneg_right (ih (by omega))
        (by unfold charge slack;positivity : 0 ≤ charge m)).trans (growth m))

theorem rate_bound (h : cool σ t T R) (hl : Fiber.linked bs.reverse) (hn : 5325 ≤ G) :
    (𝔼 u, flag (short (X u))) ≤ 1/2^39 := by
  have hu (u) : flag (short (X u)) * 5^(G-5268) ≤ tally (X u) G := by
    by_cases he : short (X u)
    · rw [flag_true he,one_mul]
      exact detects _ he
    rw [flag_false he,zero_mul]
    exact positive _ _
  have hh := (Finset.expect_le_expect (s := Finset.univ)
    fun u _ => hu u).trans ((moment t k f bs h hl G le_rfl).trans (late hn))
  rw [←Finset.expect_mul] at hh
  refine (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 5^(G-5268))).mp (hh.trans ?_)
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 57 ≤ G-5268)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ) ≤ 1/2^39 * 5^(G-5268)))
  exact le_of_eq (by ring)

theorem point (hl : Fiber.linked bs.reverse) (hn : 5325 ≤ G) :
    (𝔼 u, flag (short (X u))) ≤ flag (¬cool σ t T R) + 1/2^39 := by
  by_cases h : cool σ t T R
  · rw [flag_false (not_not.mpr h),zero_add]
    exact rate_bound t k f bs h hl hn
  rw [flag_true h]
  refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  unfold flag
  split <;> norm_num
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
