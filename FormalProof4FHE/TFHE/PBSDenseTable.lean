module
public import FormalProof4FHE.TFHE.PBSDenseNumeric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Dense
open Triple.Dormant Energy Tilt Circuit
theorem bill42 : bill 42 ≤ 1/2^123 :=
  checked (k := 133) (by decide +kernel)

theorem bill44 : bill 44 ≤ 1/2^113 :=
  checked (k := 123) (by decide +kernel)

theorem bill46 : bill 46 ≤ 1/2^103 :=
  checked (k := 113) (by decide +kernel)

theorem bill48 : bill 48 ≤ 1/2^95 :=
  checked (k := 105) (by decide +kernel)

theorem bill50 : bill 50 ≤ 1/2^87 :=
  checked (k := 97) (by decide +kernel)

theorem bill52 : bill 52 ≤ 1/2^79 :=
  checked (k := 89) (by decide +kernel)

theorem bill55 : bill 55 ≤ 1/2^69 :=
  checked (k := 79) (by decide +kernel)
end Dense
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
