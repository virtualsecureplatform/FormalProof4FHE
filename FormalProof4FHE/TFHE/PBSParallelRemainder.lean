module
public import FormalProof4FHE.TFHE.PBSParallelLayer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame advanceState)
variable (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => Merge.keys rows

open Backward (level weight)
section
variable (d : ℕ)

/-- The sole remaining discounted contribution in the direct first-hit test
after counting the first three layers. -/
def later :=
  ∑ i ∈ Finset.range (2^40-3), level rows t d (i+3) * Backward.weight (i+3)

theorem first_three (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (3+n), f i) =
      f 0 + f 1 + f 2 + ∑ i ∈ Finset.range n, f (i+3) := by
  rw [Finset.sum_range_add]
  rw [Finset.sum_congr (s₁ := Finset.range n) rfl
    (f := fun i => f (3+i)) (g := fun i => f (i+3)) (fun i _ => by rw [Nat.add_comm])]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add]

theorem decompose :
    Backward.risk rows t d =
      level rows t d 0 + level rows t d 1 / 2 + level rows t d 2 / 3 + later rows t d := by
  have hh : 3+(2^40-3:ℕ) = 2^40 := by decide
  have he := first_three (fun i => level rows t d i * Backward.weight i) (2^40-3)
  rw [hh] at he
  refine he.trans ?_
  rw [later]
  apply congrArg (· + _)
  norm_num [Backward.weight]
  ring

end
variable {d e : ℕ} {u v : ℝ}

theorem risk (hd : 42 ≤ d) (h : Mixed.witness d e)
    (h₁ : level rows t d 1 ≤ u) (h₂ : level rows t d 2 ≤ v) :
    Backward.risk rows t d ≤ 2 * (1/2^e) + u/2 + v/3 + later rows t d := by
  rw [decompose]
  exact add_le_add (add_le_add (add_le_add (Backward.one rows t hd h)
    (div_le_div_of_nonneg_right h₁ (by norm_num)))
      (div_le_div_of_nonneg_right h₂ (by norm_num))) le_rfl
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
