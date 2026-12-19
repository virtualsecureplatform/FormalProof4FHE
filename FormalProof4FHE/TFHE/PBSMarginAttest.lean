module
public import FormalProof4FHE.TFHE.PBSMarginReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
set_option exponentiation.threshold 8192

def pays {d : ℕ} (Q : Quote d) (e : ℕ) :=
  decide (1/2^2075 + (1/2^236 + Q.price) ≤ 1/2^e)

theorem certify {d : ℕ} (Q : Quote d) (e : ℕ) (h : pays Q e) :
    Mixed.witness d e := by
  obtain ⟨L⟩ := Q.certified
  have hc := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
  push_cast at hc
  exact ⟨fun laws t i j => (pair_reference L laws t i j).trans hc,
    fun laws t i => (self_reference L laws t i).trans hc⟩

theorem reference42 : Mixed.witness 42 212 := certify at42 _ (by decide +kernel)
theorem reference44 : Mixed.witness 44 196 := certify at44 _ (by decide +kernel)
theorem reference46 : Mixed.witness 46 178 := certify at46 _ (by decide +kernel)
theorem reference48 : Mixed.witness 48 161 := certify at48 _ (by decide +kernel)
theorem reference55 : Mixed.witness 55 117 := certify at55 _ (by decide +kernel)
theorem reference75 : Mixed.witness 75 52 := certify at75 _ (by decide +kernel)
theorem reference76 : Mixed.witness 76 50 := certify at76 _ (by decide +kernel)
theorem reference79 : Mixed.witness 79 45 := certify at79 _ (by decide +kernel)
theorem reference80 : Mixed.witness 80 43 := certify at80 _ (by decide +kernel)
theorem reference81 : Mixed.witness 81 42 := certify at81 _ (by decide +kernel)
theorem reference82 : Mixed.witness 82 40 := certify at82 _ (by decide +kernel)
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
