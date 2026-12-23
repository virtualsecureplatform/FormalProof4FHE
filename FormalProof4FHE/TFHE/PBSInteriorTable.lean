module
public import FormalProof4FHE.TFHE.PBSInteriorNumeric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
theorem layer42 : penalty 42 48 ≤ (2^33*(1/2^118))*(1/2^117) + (1/2^118)*(1/2^73) :=
  numeric (by decide +kernel) (by decide +kernel)

theorem layer48 : penalty 48 55 ≤ (2^33*(1/2^140))*(1/2^91) + (1/2^140)*(1/2^73) :=
  numeric (by decide +kernel) (by decide +kernel)

theorem layer55 : penalty 55 62 ≤ (2^33*(1/2^159))*(1/2^71) + (1/2^159)*(1/2^73) :=
  numeric (by decide +kernel) (by decide +kernel)

theorem layer62 : penalty 62 69 ≤ (2^33*(1/2^175))*(1/2^56) + (1/2^175)*(1/2^73) :=
  numeric (by decide +kernel) (by decide +kernel)

theorem layer69 : penalty 69 76 ≤ (2^33*(1/2^187))*(1/2^43) + (1/2^187)*(1/2^73) :=
  numeric (by decide +kernel) (by decide +kernel)

theorem end76 : Address.bill 76 ≤ 1/2^197 := Address.checked (by decide +kernel)
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
