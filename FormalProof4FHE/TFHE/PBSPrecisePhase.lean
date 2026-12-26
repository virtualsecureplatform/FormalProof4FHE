module
public import FormalProof4FHE.TFHE.PBSPrecisePremium
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
def units (s : Setup stock) : ℕ := (highWeight s + 1)*13

variable (s : Setup stock)
theorem projection_bound (e : Stored) (j : ℤ)
    (small : ∀ b i, |(e b i:ℝ)| ≤ 13) :
    |(Words.projection s.highKey (Words.extend e) j : ℝ)| ≤ units s := by
  have he (b : Bool) (k : ℤ) : |(Words.extend e b k : ℝ)| ≤ 13 := by
    have hs : |(sign k : ℝ)| = 1 := by exact_mod_cast abs_sign _
    rw [Words.extend, Int.cast_mul, abs_mul, hs, one_mul]
    exact small _ _
  simp only [Words.projection, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  refine (abs_sub _ _).trans ((add_le_add (he _ _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i => |(s.highKey i:ℝ)| * 13) ?_))).trans ?_)
  · intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he _ _) (abs_nonneg _)
  · rw [← Finset.sum_mul, high_sum, units]
    push_cast
    linarith

theorem bounded (t : Twiddles) :
    Bounded s (backend t s) (units s) := by
  let n := numerical t s
  change Bounded s n.backend _
  intro i a old rows j
  have hc := projection_bound s _ j (n.cmux_bound i a old (n.generated i rows))
  rw [Numerical.backend, extend_add, project_add, Int.cast_add]
  refine ((abs_add_le _ _).trans (add_le_add
    (contribution_le _ (n.key_bound i rows) _ _ _) hc)).trans ?_
  simp
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
