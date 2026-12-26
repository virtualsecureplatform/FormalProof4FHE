module
public import FormalProof4FHE.TFHE.PBSHarmonicBoundary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ}
open scoped Classical

variable (P : Z → Prop) (k v : Z)

theorem average {X : Type} [Fintype X] (f : X → ℂ) :
    ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  simp only [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem mass :
    ‖piece P k v‖ ≤ 𝔼 a, flag (P a) := by
  refine (average _).trans ?_
  refine Finset.expect_le_expect fun a _ => ?_
  rw [norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (flag_nonneg _)]

theorem endpoint (h : segment P) :
    ‖chi k - 1‖ * ‖piece P k v‖ ≤ 2/65536 := by
  rw [← norm_mul,difference]
  refine (average _).trans ?_
  simp only [norm_mul,unit,one_mul,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (variation P h) (by positivity)

/-- The body correction is included, so one mask-bin label may
contribute two intervals. Each interval has cyclic variation at most two. -/
theorem consecutive (s : Setup stock) (x : Errors stock) (i : RoundIdx)
    (r : Cipher × Vector) (y : ColumnLaw.Cell) :
    segment (fun w => ColumnLaw.see s x i r w = y) := by
  intro a b ha hb
  exact SliceCell.endpoint s (Response.lowPhase s x r.1 0) r.2 i (ha.1.trans hb.1.symm)
    (fun h => ha.2 (h.trans ha.1)) (fun h => hb.2 (h.trans hb.1))
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
