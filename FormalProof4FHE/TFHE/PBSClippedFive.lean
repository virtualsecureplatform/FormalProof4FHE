module
public import FormalProof4FHE.TFHE.PBSClippedNumbers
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
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

theorem five {d e : ℕ} {a : ℝ} (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e)
    (ha : 0 < a) :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 d)) ≤
      reserve + (8357/(4*a) + 8357/(4*a) + (a+a+a*a)*(1/2^e)) := by
  refine (joint rows t b c 1 1 d hd hu h ha.le ha.le).trans ?_
  rw [Nat.cast_one,mul_one]
  exact add_le_add le_rfl (add_le_add (add_le_add
    (Overflow.second rows t b ha) (Overflow.second rows t c ha)) le_rfl)

theorem five42 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 42)) ≤ 1/2^56 :=
  (five rows t b c (by decide) (by decide) Mixed.at42
    (by positivity : (0:ℝ) < 2^69)).trans (by norm_num [reserve])

theorem five44 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 44)) ≤ 1/2^49 :=
  (five rows t b c (by decide) (by decide) Mixed.at44
    (by positivity : (0:ℝ) < 2^63)).trans (by norm_num [reserve])

theorem five46 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 46)) ≤ 1/2^43 :=
  (five rows t b c (by decide) (by decide) Mixed.at46
    (by positivity : (0:ℝ) < 2^57)).trans (by norm_num [reserve])

theorem five48 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 48)) ≤ 3/2^40 :=
  (five rows t b c (by decide) (by decide) Mixed.at48
    (by positivity : (0:ℝ) < 2^51)).trans (by norm_num [reserve])
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
