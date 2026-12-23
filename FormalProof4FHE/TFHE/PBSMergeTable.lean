module
public import FormalProof4FHE.TFHE.PBSMergeBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
set_option exponentiation.threshold 8192

theorem covers42 : covers 42 (2^78) 266287969565 :=
  budget (by decide) (by decide) (by positivity) Address.bill42 Dense.bill42 (by norm_num)

theorem covers44 : covers 44 (2^73) 8588883229 :=
  budget (by decide) (by decide) (by positivity) Address.bill44 Dense.bill44 (by norm_num)

theorem covers46 : covers 46 (2^63) 8385821 :=
  budget (by decide) (by decide) (by positivity) Address.bill46 Dense.bill46 (by norm_num)

theorem covers48 : covers 48 (2^55) 29981 :=
  budget (by decide) (by decide) (by positivity) Address.bill48 Dense.bill48 (by norm_num)

variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (g : ℕ)

theorem chain42 (hq : increase rows t b 42 g ≤ g*(266287969565:ℝ)) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  certified rows t b g covers42 hq

theorem chain44 (hq : increase rows t b 44 g ≤ g*(8588883229:ℝ)) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  certified rows t b g covers44 hq

theorem chain46 (hq : increase rows t b 46 g ≤ g*(8385821:ℝ)) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  certified rows t b g covers46 hq

theorem chain48 (hq : increase rows t b 48 g ≤ g*(29981:ℝ)) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  certified rows t b g covers48 hq
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
