module
public import FormalProof4FHE.TFHE.PBSBackwardChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d e : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

/-- The new reference law at a fixed key is only used in a count.
The second moment is over the actual shared key. -/
theorem transfer (S : Key → Frame → Prop) {a : ℝ} (ha : 0 ≤ a) :
    2*a * mass μ (move (advanceState t) (bad t d) (allowed t d) S) ≤
      6964 + a^2 * mass μ S := by
  have he := Merge.comparison μ (uniform Frame) (fun _ _ => True) (advanceState t) S a
  rw [from_keys μ S]
  refine le_trans ?_ (he.trans (add_le_add (Basin.moment rows t) le_rfl))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Merge.split μ (uniform Frame) (fun k x => True ∧ S k (advanceState t k x))]
  unfold mass average
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [uniform_mean]
  refine Finset.expect_le_expect fun x _ => ?_
  by_cases h : move (advanceState t) (bad t d) (allowed t d) S k x
  · have hp : True ∧ S k (advanceState t k x) := ⟨trivial,h.2⟩
    simp only [flag_true h,flag_true hp,le_refl]
  simp only [flag_false h]
  exact flag_nonneg _

def level (d n : ℕ) := mass μ (layer (advanceState t) (bad t d) (allowed t d) n)

theorem step (n : ℕ) {a : ℝ} (ha : 0 < a) :
    level rows t d (n+1) ≤ (6964 + a^2 * level rows t d n)/(2*a) := by
  rw [le_div_iff₀' (by positivity)]
  unfold level
  rw [layer]
  exact transfer rows t _ ha.le

theorem second (hd : 42 ≤ d) (h : Mixed.witness d e) {a : ℝ} (ha : 0 < a) :
    level rows t d 1 ≤ (6964 + a^2 * (2 * (1/2^e)))/(2*a) := by
  refine (step rows t 0 ha).trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity))
  exact one rows t hd h

theorem level42 : level rows t 42 1 ≤ 1/2^99 := by
  exact (second rows t le_rfl Margin.reference42 (by positivity : (0:ℝ) < 2^112)).trans
    (by norm_num)

theorem level44 : level rows t 44 1 ≤ 1/2^91 := by
  exact (second rows t (by decide) Margin.reference44 (by positivity : (0:ℝ) < 2^104)).trans
    (by norm_num)

theorem level48 : level rows t 48 1 ≤ 1/2^73 := by
  exact (second rows t (by decide) Margin.reference48 (by positivity : (0:ℝ) < 2^86)).trans
    (by norm_num)
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
