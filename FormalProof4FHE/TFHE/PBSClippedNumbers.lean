module
public import FormalProof4FHE.TFHE.PBSClippedBudget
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
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool) (m n : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

theorem arms42
    (hx : Overflow.value rows t b m (2^78) ≤ (m+1:ℕ)*(1/2^40))
    (hy : Overflow.value rows t c n (2^78) ≤ (n+1:ℕ)*(1/2^40)) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n 42)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  enough rows t b c m n _ (by decide) (by decide) Mixed.at42
    (by positivity) (by norm_num [reserve]) hx hy

theorem pairs42
    (hx : Fintype.card Frame * Renewal.coincide rows t b m ≤ (m+1:ℕ)*2^40)
    (hy : Fintype.card Frame * Renewal.coincide rows t c n ≤ (n+1:ℕ)*2^40) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n 42)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  arms42 rows t b c m n (via_pairs rows t b m (by positivity) (by norm_num) hx)
    (via_pairs rows t c n (by positivity) (by norm_num) hy)

theorem arms44
    (hx : Overflow.value rows t b m (2^68) ≤ (m+1:ℕ)*(1/2^40))
    (hy : Overflow.value rows t c n (2^68) ≤ (n+1:ℕ)*(1/2^40)) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n 44)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  enough rows t b c m n _ (by decide) (by decide) Mixed.at44
    (by positivity) (by norm_num [reserve]) hx hy

theorem pairs44
    (hx : Fintype.card Frame * Renewal.coincide rows t b m ≤ (m+1:ℕ)*2^30)
    (hy : Fintype.card Frame * Renewal.coincide rows t c n ≤ (n+1:ℕ)*2^30) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n 44)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  arms44 rows t b c m n (via_pairs rows t b m (by positivity) (by norm_num) hx)
    (via_pairs rows t c n (by positivity) (by norm_num) hy)

theorem arms46
    (hx : Overflow.value rows t b m (2^59) ≤ (m+1:ℕ)*(1/2^40))
    (hy : Overflow.value rows t c n (2^59) ≤ (n+1:ℕ)*(1/2^40)) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n 46)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  enough rows t b c m n _ (by decide) (by decide) Mixed.at46
    (by positivity) (by norm_num [reserve]) hx hy

theorem pairs46
    (hx : Fintype.card Frame * Renewal.coincide rows t b m ≤ (m+1:ℕ)*2^21)
    (hy : Fintype.card Frame * Renewal.coincide rows t c n ≤ (n+1:ℕ)*2^21) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n 46)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  arms46 rows t b c m n (via_pairs rows t b m (by positivity) (by norm_num) hx)
    (via_pairs rows t c n (by positivity) (by norm_num) hy)

theorem arms48
    (hx : Overflow.value rows t b m (2^51) ≤ (m+1:ℕ)*(1/2^40))
    (hy : Overflow.value rows t c n (2^51) ≤ (n+1:ℕ)*(1/2^40)) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n 48)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  enough rows t b c m n _ (by decide) (by decide) Mixed.at48
    (by positivity) (by norm_num [reserve]) hx hy

theorem pairs48
    (hx : Fintype.card Frame * Renewal.coincide rows t b m ≤ (m+1:ℕ)*2^13)
    (hy : Fintype.card Frame * Renewal.coincide rows t c n ≤ (n+1:ℕ)*2^13) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n 48)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  arms48 rows t b c m n (via_pairs rows t b m (by positivity) (by norm_num) hx)
    (via_pairs rows t c n (by positivity) (by norm_num) hy)
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
