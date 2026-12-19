module
public import FormalProof4FHE.TFHE.PBSHybridCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
set_option exponentiation.threshold 8192
open Margin (Quote)

theorem budget42 : Budget 42 190 193 :=
  checked (w := 205) Compensated.at42 (by decide +kernel)

theorem budget44 : Budget 44 184 195 :=
  checked (w := 209) Compensated.at44 (by decide +kernel)

theorem budget46 : Budget 46 165 176 :=
  checked (w := 213) Compensated.at46 (by decide +kernel)

theorem budget48 : Budget 48 148 159 :=
  checked (w := 216) Compensated.at48 (by decide +kernel)

theorem budget55 : Budget 55 102 114 :=
  checked (w := 226) Compensated.at55 (by decide +kernel)

theorem budget69 : Budget 69 49 61 :=
  checked (w := 240) Compensated.at69 (by decide +kernel)

theorem budget72 : Budget 72 42 53 :=
  checked (w := 242) Compensated.at72 (by decide +kernel)

theorem budget78 : Budget 78 29 41 :=
  checked (w := 246) Compensated.at78 (by decide +kernel)

theorem budget86 : Budget 86 17 28 :=
  checked (w := 251) Compensated.at86 (by decide +kernel)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
