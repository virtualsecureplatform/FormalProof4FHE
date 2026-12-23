module
public import FormalProof4FHE.TFHE.PBSRMSIncident
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
variable (q : Dyadic.Rate) (r : ℕ) {n d : ℕ}
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem paid_any (d : ℕ) (os : List Op) (hr : r ≤ 222) :
    (stockLaw rows (n+1)).real {v | ¬Spectral.exception v ∧ Precise.paidAny bits t d v os} ≤
      os.length * total q r 36 d := by
  induction os with
  | nil => simp [Precise.paidAny]
  | cons o os ih =>
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih (covered q r bits rows t d os o hr)).trans ?_))
    · exact fun _ hv => and_or_left.mp hv
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
