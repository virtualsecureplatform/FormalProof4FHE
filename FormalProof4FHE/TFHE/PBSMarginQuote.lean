module
public import FormalProof4FHE.TFHE.PBSMarginLocal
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
/-- A rational price for a rotation, with a checked conditional
bound for each secret. The proof fields play no role in the arithmetic. -/
structure Quote (d : ℕ) where
  price : ℚ
  certified : Nonempty (Limit d price)

variable (r : Rate) (n d k : ℕ) (b : ℚ)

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

theorem price_nonneg {d : ℕ} (Q : Quote d) : 0 ≤ Q.price := by
  obtain ⟨h⟩ := Q.certified
  exact (Rat.cast_nonneg (K := ℝ)).mp
    ((Finset.expect_nonneg fun i _ => h.nonnegative i).trans h.mean)
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
