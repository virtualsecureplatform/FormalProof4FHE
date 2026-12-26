module
public import FormalProof4FHE.TFHE.PBSPivotRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open FourStep (Rate miss paid_bound case_split cleared)
open Circuit.Radius (missed)
set_option exponentiation.threshold 8192
variable {n d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint_bound (h₀ : 55 ≤ d) (hd : d ≤ 256) (hr : Rate d c) (os : List Op)
    (hc : Fiber.linked os) (hn : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79) + os.length * (1/2^57) + os.length * (c:ℝ)/2^50 := by
  have hh := (measureReal_union_le _ _).trans (add_le_add
    (interrupted_bound bits rows t _ hc hn) (FourStep.paid_bound bits rows t hr os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (Radius.base_bound rows os) hh).trans (le_of_eq (by ring))))
  exact fun v hv => or_iff_not_imp_left.mpr fun hb => or_iff_not_imp_left.mpr fun hp =>
    FourStep.case_split bits t h₀ hd os v hv hb hp

theorem linked_local (hr : Rate d c) (os : List Op) (o : Op) (h : Fiber.linked (o::os))
    (hn : (o::os).length ≤ 4933) :
    (stockLaw rows (n+1)).real {v | ¬ exceptional v.1 ∧ FourStep.miss d bits t os o v} ≤
      (o::os).length * (1/2^57) + (c:ℝ)/2^50 := by
  have hb := (measureReal_union_le _ _).trans
    (add_le_add (interrupted_bound bits rows t _ h hn) (hr bits rows t os o))
  refine (measureReal_mono ?_).trans hb
  exact fun v hv => or_iff_not_imp_left.mpr fun hn => ⟨hv.1,hv.2,cleared bits t os o v hn⟩

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
