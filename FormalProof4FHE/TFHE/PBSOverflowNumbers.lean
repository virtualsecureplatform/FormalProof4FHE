module
public import FormalProof4FHE.TFHE.PBSOverflowBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
set_option exponentiation.threshold 18000
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

theorem cardinality : (Fintype.card Frame:ℝ) ≤ 2^6942 := by
  have h : Fintype.card Frame ≤ 2^6942 := by
    simp only [Frame,Transport.Angles,RoundIdx,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    decide +kernel
  exact_mod_cast h

theorem collision (j c v : ℕ) (he : c + v = 6969)
    (hp : Renewal.coincide rows t b j ≤ 1/2^v) :
    value rows t b j (2^c) ≤ 4934/2^41 := by
  refine (previous_test rows t b (by positivity : (0:ℝ) < 2^c) j).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul cardinality hp
    measureReal_nonneg (by positivity)) (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity),←mul_div_assoc,div_le_iff₀ (by positivity),
    mul_assoc _ (4*(2:ℝ)^c),mul_assoc (4:ℝ),←pow_add,he]
  norm_num

theorem chain42 (g : ℕ) (hv : value rows t b Renewal.horizon (2^156) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  universal rows t b (by decide) (by decide) Mixed.at42 rfl g hv

theorem once42 (g : ℕ) (hp : Renewal.coincide rows t b Renewal.horizon ≤ 1/2^6813) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  chain42 rows t b g (collision rows t b _ _ _ rfl hp)

theorem chain44 (g : ℕ) (hv : value rows t b Renewal.horizon (2^136) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  universal rows t b (by decide) (by decide) Mixed.at44 rfl g hv

theorem once44 (g : ℕ) (hp : Renewal.coincide rows t b Renewal.horizon ≤ 1/2^6833) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  chain44 rows t b g (collision rows t b _ _ _ rfl hp)

theorem chain46 (g : ℕ) (hv : value rows t b Renewal.horizon (2^118) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  universal rows t b (by decide) (by decide) Mixed.at46 rfl g hv

theorem once46 (g : ℕ) (hp : Renewal.coincide rows t b Renewal.horizon ≤ 1/2^6851) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  chain46 rows t b g (collision rows t b _ _ _ rfl hp)

theorem chain48 (g : ℕ) (hv : value rows t b Renewal.horizon (2^102) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  universal rows t b (by decide) (by decide) Mixed.at48 rfl g hv

theorem once48 (g : ℕ) (hp : Renewal.coincide rows t b Renewal.horizon ≤ 1/2^6867) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  chain48 rows t b g (collision rows t b _ _ _ rfl hp)
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
