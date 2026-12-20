module
public import FormalProof4FHE.TFHE.PBSPrioritySecond
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber

variable (k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
  (os : List Op) (hn : k+2 ≤ os.length)

include hn
theorem weight_lower (w : Sample) :
    flag (deficient k s t input os w) * ((os.length-k:ℕ) * ((os.length-k:ℕ)-1:ℝ)) ≤
      pairs k (prior s t input w os) := by
  by_cases h : deficient k s t input os w
  · rw [flag_true h,one_mul]
    have hu := missing k s t input w os h.1 h.2
    have hj : (height (prior s t input w os) : ℝ)+1 ≤ k := by
      exact_mod_cast (show height (prior s t input w os)+1 ≤ k from h.2)
    have hf : ((os.length-k:ℕ):ℝ) ≤ score k (prior s t input w os) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    have hp : (1:ℝ) ≤ (os.length-k:ℕ) := by exact_mod_cast (show 1 ≤ os.length-k by omega)
    exact mul_le_mul hf (sub_le_sub hf le_rfl) (sub_nonneg.mpr hp) (score_nonneg _ _)
  rw [flag_false h,zero_mul]
  exact pairs_nonneg _ _

theorem deficit (hl : Fiber.linked os) :
    (𝔼 R, 𝔼 W, flag (deficient k s t input os (R,W,r))) ≤ charge k os.length := by
  have hp : (1:ℝ) < (os.length-k:ℕ) := by exact_mod_cast (show 1 < os.length-k by omega)
  apply (le_div_iff₀ (mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hp))).mpr
  simp only [Finset.expect_mul]
  refine le_trans ?_ (second k s t input r os hl)
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => weight_lower _ _ _ _ _ hn _
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
