module
public import FormalProof4FHE.TFHE.PBSPriorityFactorial
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber

theorem add_second {α : Type} [Fintype α] [Nonempty α] {f g : α → ℝ} {n b : ℝ}
    (hn : 0 ≤ n) (hb : 0 ≤ b)
    (hf : (𝔼 a, f a ^ 2) ≤ n^2 * b) (hg : (𝔼 a, g a ^ 2) ≤ b) :
    (𝔼 a, (f a + g a)^2) ≤ (n+1)^2 * b := by
  have h : (𝔼 a, f a * g a) ≤ n * b := by
    apply le_of_sq_le_sq _ (mul_nonneg hn hb)
    refine (Smooth.cauchy f g).trans ((mul_le_mul hf hg
      (Finset.expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have he (a) : (f a + g a)^2 = f a^2 + 2 * (f a * g a) + g a^2 := by ring
  simp only [he,Finset.expect_add_distrib,← Finset.mul_expect]
  linarith only [hf,hg,h]

variable (k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)

theorem total (os : List Op) : (𝔼 R, allowance k s t r R os ^ 2) ≤
    (os.length:ℝ)^2 * expense (width k) := by
  induction os with
  | nil => simp [allowance]
  | cons o os ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,allowance]
    exact add_second (Nat.cast_nonneg os.length) (expense_nonneg (width_pos k))
      ih (mean_rate _ _ _ _ (width_pos _))

theorem second (os : List Op) (hl : Fiber.linked os) :
    (𝔼 R, 𝔼 W, pairs k (prior s t input (R,W,r) os)) ≤ (os.length:ℝ)^2 * expense (width k) :=
  (Finset.expect_le_expect (fun R _ => (factorial k s t input r R os hl).2)).trans (total k s t r os)

def deficient (os : List Op) (w : Sample) :=
  Signed.clear t s input w os ∧ height (prior s t input w os) < k

def charge (m : ℕ) : ℝ := (m:ℝ)^2 * expense (width k) / ((m-k:ℕ) * ((m-k:ℕ)-1:ℝ))

theorem charge_nonneg (m : ℕ) (h : k+2 ≤ m) : 0 ≤ charge k m := by
  have hp : (1:ℝ) ≤ (m-k:ℕ) := by exact_mod_cast (show 1 ≤ m-k by omega)
  exact div_nonneg (mul_nonneg (sq_nonneg _) (expense_nonneg (width_pos _)))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp))
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
