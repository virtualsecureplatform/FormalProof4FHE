module
public import FormalProof4FHE.TFHE.PBSClippedJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Clipped
open Triple.Dormant
set_option exponentiation.threshold 2048
open Merge (Key Frame state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool) (m n : ℕ) (d : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

theorem enough {e : ℕ} {a : ℝ} (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e)
    (ha : 0 ≤ a) (hs : reserve + (a*2^40 + a*a)*(1/2^e) ≤ 1/2^40)
    (hx : Overflow.value rows t b m a ≤ (m+1:ℕ)*(1/2^40))
    (hy : Overflow.value rows t c n a ≤ (n+1:ℕ)*(1/2^40)) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n d)) ≤ (m+n+3:ℕ)*(1/2^40) := by
  by_cases hg : 2^40 ≤ m+n+3
  · refine ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ).trans ?_
    rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hg
  refine (joint rows t b c m n d hd hu h ha ha).trans ?_
  have hm : a*m + a*n + a*a ≤ a*2^40 + a*a := by
    rw [←mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show m+n ≤ 2^40 by omega)) ha) le_rfl
  refine (add_le_add le_rfl (add_le_add (add_le_add hx hy)
    (mul_le_mul_of_nonneg_right hm (by positivity)))).trans ?_
  push_cast
  linarith only [hs]

theorem via_pairs {a A : ℝ} (ha : 0 < a) (hA : A ≤ 4*a*(1/2^40))
    (hc : Fintype.card Frame * Renewal.coincide rows t b m ≤ (m+1:ℕ)*A) :
    Overflow.value rows t b m a ≤ (m+1:ℕ)*(1/2^40) := by
  refine (Overflow.previous_test rows t b ha m).trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact hc.trans ((mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (↑(m+1:ℕ):ℝ))).trans_eq (by ring))
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
