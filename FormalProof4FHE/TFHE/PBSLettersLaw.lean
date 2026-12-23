module
public import FormalProof4FHE.TFHE.PBSLettersTape
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Letters
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

variable (k : Response.Fixed) (t : Twiddles)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

variable (s : Setup stock) (r : RowWords)

theorem mean : (𝔼 V, maximum t s r V) ≤ 1/2^5449 := by
  simp only [maximum,Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun p _ => Pair.mean_cost s t r true p).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  norm_num

theorem markov :
    (𝔼 V, flag (¬ maximum t s r V ≤ 1/2^5380)) ≤ 1/2^69 := by
  have he (V) : flag (¬ maximum t s r V ≤ 1/2^5380) * (1/2^5380) ≤ maximum t s r V := by
    by_cases h : maximum t s r V ≤ 1/2^5380
    · rw [flag_false (not_not.mpr h),zero_mul]
      exact Finset.sum_nonneg fun _ _ => Pair.nonneg _ _ _ _ _ _
    rw [flag_true h,one_mul]
    exact le_of_not_ge h
  have hu := (Finset.expect_le_expect (s := Finset.univ) fun V _ => he V).trans (mean t s r)
  rw [←Finset.expect_mul] at hu
  exact (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 1/2^5380)).mp
    (hu.trans (by norm_num))

theorem rare (rows : RowLaws stock) (n : ℕ) :
    Hybrid.mean rows (fun a : Hybrid.Base n => flag (¬valid a.1 t)) ≤ 1/2^69 :=
  Sparse.fixed rows (fun a V b => flag (¬ maximum t (secret a) b V ≤ 1/2^5380))
    fun a b => markov t (secret a) b
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
