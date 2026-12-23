module
public import FormalProof4FHE.TFHE.PBSParallelLaw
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

open Backward (level layer)
variable {d e : ℕ}

theorem transfer (n : ℕ) {a : ℝ} (ha : 0 < a) :
    level rows t d (n+2) ≤ 1/2^1238 + (2^45 + a^2 * level rows t d n)/(2*a) := by
  let T := advanceState t
  let B := Backward.bad t d
  let A := Backward.allowed t d
  let F := layer T B A n
  let Q := fun q z => admitted t q z ∧ F q (double t q z)
  have h₁ : level rows t d (n+2) ≤ Backward.mass μ (fun q z => ¬admitted t q z) + Backward.mass μ Q := by
    unfold level Backward.mass Backward.average
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [←mul_add,←Finset.expect_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun z _ =>
      flag_union fun h => ?_) measureReal_nonneg
    exact or_iff_not_imp_left.mpr fun hp => ⟨not_not.mp hp,h.2.2⟩
  refine h₁.trans (add_le_add (missed rows t) ?_)
  rw [le_div_iff₀' (by positivity)]
  have he := Merge.comparison μ (uniform Frame) (admitted t) (double t) F a
  have heq : Backward.mass μ Q = ((μ).prod (uniform Frame)).real {w | Q w.1 w.2} := by
    rw [Merge.split μ (uniform Frame) Q]
    unfold Backward.mass Backward.average
    apply Finset.sum_congr rfl
    intro q _
    rw [uniform_mean]
  rw [heq]
  refine he.trans (add_le_add (moment rows t) ?_)
  unfold level
  rw [Backward.from_keys]

theorem third (hd : 42 ≤ d) (h : Mixed.witness d e) {a : ℝ} (ha : 0 < a) :
    level rows t d 2 ≤ 1/2^1238 + (2^45 + a^2 * (2 * (1/2^e)))/(2*a) := by
  refine (transfer rows t 0 ha).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)))
  exact Backward.one rows t hd h

theorem level42 : level rows t 42 2 ≤ 1/2^82 := by
  exact (third rows t le_rfl Margin.reference42 (by positivity : (0:ℝ) < 2^128)).trans
    (by norm_num)

theorem level44 : level rows t 44 2 ≤ 1/2^74 := by
  exact (third rows t (by decide) Margin.reference44 (by positivity : (0:ℝ) < 2^120)).trans
    (by norm_num)

theorem level48 : level rows t 48 2 ≤ 1/2^57 := by
  exact (third rows t (by decide) Margin.reference48 (by positivity : (0:ℝ) < 2^103)).trans
    (by norm_num)
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
