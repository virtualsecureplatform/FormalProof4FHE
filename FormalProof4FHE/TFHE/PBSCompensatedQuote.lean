module
public import FormalProof4FHE.TFHE.PBSCompensatedEstimate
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
open Margin (Limit Quote)
def limit {b : ℝ} (r : Pair) (n d : ℕ) (hn : n ≤ 222) (h : bill r n d ≤ b) : Limit d b where
  atKey k := 511 * cell r n d k
  nonnegative _ := by unfold cell; positivity
  mean := by rw [← Finset.mul_expect]; exact (rate r n d).trans h
  inside k t v j l ha := mul_le_mul_of_nonneg_left (cell_bound r n d _ t v j l hn ha) (by norm_num)

variable (r : Pair) (n d k : ℕ) (b : ℚ)

def test : Bool :=
  let v := gap r n d - k*logTwoUpper
  decide (n ≤ 222 ∧ 0 ≤ v ∧ 511*(2/Tilt.lower k v + 1/2^n) ≤ b)

def quote (h : test r n d k b) : Quote d where
  price := b
  certified := by
    obtain ⟨hn,hp,hq⟩ := of_decide_eq_true h
    refine ⟨limit r n d hn ?_⟩
    have hh := lower_bound r n d k _ hp rfl
    have ht := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at ht hh
    unfold bill
    refine le_trans ?_ ht
    gcongr
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
