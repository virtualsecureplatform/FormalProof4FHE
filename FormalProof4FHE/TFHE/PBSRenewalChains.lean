module
public import FormalProof4FHE.TFHE.PBSRenewalLong
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (g : ℕ)

theorem chain42 (he : running rows t b 42 (min g (2^40)) 18370042142555897855) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b g covers42 (by norm_num) (by norm_num) he

theorem chain44 (he : running rows t b 44 (min g (2^40)) 17592185974655) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b g covers44 (by norm_num) (by norm_num) he

theorem chain46 (he : running rows t b 46 (min g (2^40)) 134217727) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b g covers46 (by norm_num) (by norm_num) he

theorem chain48 (he : running rows t b 48 (min g (2^40)) 8191) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b g covers48 (by norm_num) (by norm_num) he
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
