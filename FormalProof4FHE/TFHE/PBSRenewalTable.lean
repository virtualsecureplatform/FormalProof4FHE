module
public import FormalProof4FHE.TFHE.PBSRenewalBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
set_option exponentiation.threshold 8192

theorem covers42 : covers 42 (2^143) 10099037469237676946359874221341 :=
  budget (by decide) (by decide) (by positivity) (by decide) Dyadic.bill42 (by norm_num)

theorem covers44 : covers 44 (2^123) 9671406518566067820819741 :=
  budget (by decide) (by decide) (by positivity) (by decide) Dyadic.bill44 (by norm_num)

theorem covers46 : covers 46 (2^106) 73786976294835971357 :=
  budget (by decide) (by decide) (by positivity) (by decide) Dyadic.bill46 (by norm_num)

theorem covers48 : covers 48 (2^92) 4503599627367709 :=
  budget (by decide) (by decide) (by positivity) (by decide) Dyadic.bill48 (by norm_num)
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
