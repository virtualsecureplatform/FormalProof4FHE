module
public import FormalProof4FHE.TFHE.PBSMarginIncident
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
variable {d n : ℕ} {c : ℝ} (L : Limit d c)
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
include L

theorem paid_any (os : List Op) :
    (stockLaw rows (n+1)).real {v | ¬Spectral.exception v ∧ Precise.paidAny bits t d v os} ≤
      os.length * (1/2^66+c) := by
  induction os with
  | nil => simp [Precise.paidAny]
  | cons o os ih =>
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih (covered L bits rows t os o)).trans ?_))
    · exact fun _ hv => and_or_left.mp hv
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

/-- The shared mask energy exception is paid only once over the whole circuit. -/
theorem joint (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) (b : ℝ)
    (hb : (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t os)) ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      1/2^896 + (Precise.initial os.length + b + os.length * (1/2^66+c)) := by
  have hh := (measureReal_union_le _ _).trans (add_le_add hb (paid_any L bits rows t os))
  rw [add_assoc (Precise.initial _)]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (Spectral.shared rows (n+1)) ((measureReal_union_le _ _).trans
    (add_le_add (Precise.base_bound rows os) hh))))
  exact fun v hv => or_iff_not_imp_left.mpr fun he => or_iff_not_imp_left.mpr fun hu =>
    or_iff_not_imp_left.mpr fun hp => ⟨he,
      Precise.split_missed bits t h₀ hd os v (Tilt.missed bits t h₀ os v hv) hu hp⟩


end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
