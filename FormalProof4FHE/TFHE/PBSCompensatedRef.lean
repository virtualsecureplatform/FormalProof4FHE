module
public import FormalProof4FHE.TFHE.PBSCompensatedScope
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
set_option exponentiation.threshold 8192

theorem reference42 : Mixed.witness 42 213 := Margin.certify at42 _ (by decide +kernel)
theorem reference44 : Mixed.witness 44 207 := Margin.certify at44 _ (by decide +kernel)
theorem reference46 : Mixed.witness 46 188 := Margin.certify at46 _ (by decide +kernel)
theorem reference48 : Mixed.witness 48 171 := Margin.certify at48 _ (by decide +kernel)
theorem reference55 : Mixed.witness 55 125 := Margin.certify at55 _ (by decide +kernel)
theorem reference76 : Mixed.witness 76 56 := Margin.certify at76 _ (by decide +kernel)
theorem reference77 : Mixed.witness 77 54 := Margin.certify at77 _ (by decide +kernel)
theorem reference78 : Mixed.witness 78 52 := Margin.certify at78 _ (by decide +kernel)
theorem reference79 : Mixed.witness 79 50 := Margin.certify at79 _ (by decide +kernel)
theorem reference80 : Mixed.witness 80 49 := Margin.certify at80 _ (by decide +kernel)
theorem reference81 : Mixed.witness 81 47 := Margin.certify at81 _ (by decide +kernel)
theorem reference82 : Mixed.witness 82 45 := Margin.certify at82 _ (by decide +kernel)
theorem reference83 : Mixed.witness 83 44 := Margin.certify at83 _ (by decide +kernel)
theorem reference84 : Mixed.witness 84 42 := Margin.certify at84 _ (by decide +kernel)
theorem reference85 : Mixed.witness 85 41 := Margin.certify at85 _ (by decide +kernel)
theorem reference86 : Mixed.witness 86 40 := Margin.certify at86 _ (by decide +kernel)
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
