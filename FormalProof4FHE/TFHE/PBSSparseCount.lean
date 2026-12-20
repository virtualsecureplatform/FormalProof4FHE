module
public import FormalProof4FHE.TFHE.PBSSparseMean
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable {n : ℕ} (j : Fin n) (l m : ℕ)
set_option exponentiation.threshold 18000

/-- A generating function counts candidate subsets without counting
an order on the earlier gates. -/
theorem polynomial (x : ℚ) (hx : 0 ≤ x) (ht : x ≤ 1) :
    ((earlier j (l+1)).card : ℚ) * x^l ≤ (1+x)^n := by
  let B := earlier j (l+1)
  have hu : B ⊆ (Finset.univ : Finset (Fin n)).powerset :=
    fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
  have he : (1+x)^n = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, x^I.card := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_one_add (f := fun _ : Fin n => x) Finset.univ
  rw [he]
  have hh : ((earlier j (l+1)).card : ℚ) * x^l = ∑ _ ∈ B, x^l := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [hh]
  refine le_trans (b := ∑ I ∈ B, x^I.card) (Finset.sum_le_sum fun I hi =>
    pow_le_pow_of_le_one hx ht (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)

theorem count {N : ℕ} (hn : n ≤ N) (u : ℚ) (hu : 1 ≤ u)
    (hc : (1+1/u)^N*u^l ≤ 2^m) : (earlier j (l+1)).card ≤ 2^m := by
  have hp : 0 < u := by linarith
  have hb := (polynomial j l (1/u) (by positivity)
    (div_le_self (by norm_num) hu)).trans (pow_le_pow_right₀ (by simp;positivity) hn)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at hb
  have he := ((div_le_iff₀ (by positivity)).mp hb).trans hc
  exact_mod_cast he

theorem geometric (x : ℚ) (hx : 0 ≤ x) (a : ℕ) :
    (1-a*x)*(1+x)^a ≤ 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ,pow_succ,mul_comm ((1+x)^a),←mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ (1+x)^a)).trans ih
    nlinarith [show 0 ≤ (a+1:ℚ)*x^2 by positivity]
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
