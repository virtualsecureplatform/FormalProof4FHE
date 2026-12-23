module
public import FormalProof4FHE.TFHE.PBSAddressNumeric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
theorem bill42 : bill 42 ≤ 1/2^118 := checked (by decide +kernel)

theorem bill44 : bill 44 ≤ 1/2^126 := checked (by decide +kernel)

theorem bill46 : bill 46 ≤ 1/2^133 := checked (by decide +kernel)

theorem bill48 : bill 48 ≤ 1/2^140 := checked (by decide +kernel)

theorem bill50 : bill 50 ≤ 1/2^146 := checked (by decide +kernel)

theorem bill52 : bill 52 ≤ 1/2^152 := checked (by decide +kernel)

theorem bill55 : bill 55 ≤ 1/2^159 := checked (by decide +kernel)

theorem bill64 : bill 64 ≤ 1/2^178 := checked (by decide +kernel)

theorem bill65 : bill 65 ≤ 1/2^180 := checked (by decide +kernel)

theorem bill66 : bill 66 ≤ 1/2^182 := checked (by decide +kernel)
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
