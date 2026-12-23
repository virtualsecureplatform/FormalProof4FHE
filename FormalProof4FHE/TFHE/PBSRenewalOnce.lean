module
public import FormalProof4FHE.TFHE.PBSRenewalHorizon
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
set_option exponentiation.threshold 18000
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (g : ℕ)

theorem size42 : Fintype.card Merge.Frame ≤ (2786 + 10099037469237676946359874221341)*2^6839 := by
  simp only [Merge.Frame,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  decide +kernel

theorem once42 (hp : coincide rows t b horizon ≤ 1/2^6839) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  universal rows t b g covers42 (by exact_mod_cast size42) hp

theorem size44 : Fintype.card Merge.Frame ≤ (2786 + 9671406518566067820819741)*2^6859 := by
  simp only [Merge.Frame,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  decide +kernel

theorem once44 (hp : coincide rows t b horizon ≤ 1/2^6859) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  universal rows t b g covers44 (by exact_mod_cast size44) hp

theorem size46 : Fintype.card Merge.Frame ≤ (2786 + 73786976294835971357)*2^6876 := by
  simp only [Merge.Frame,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  decide +kernel

theorem once46 (hp : coincide rows t b horizon ≤ 1/2^6876) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  universal rows t b g covers46 (by exact_mod_cast size46) hp

theorem size48 : Fintype.card Merge.Frame ≤ (2786 + 4503599627367709)*2^6890 := by
  simp only [Merge.Frame,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  decide +kernel

theorem once48 (hp : coincide rows t b horizon ≤ 1/2^6890) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  universal rows t b g covers48 (by exact_mod_cast size48) hp
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
