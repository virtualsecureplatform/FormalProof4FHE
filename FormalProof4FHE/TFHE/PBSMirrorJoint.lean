module
public import FormalProof4FHE.TFHE.PBSMirrorIncident
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
open FourStep (paidAny case_split)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem paid_any (d : ℕ) (os : List Op) :
    (stockLaw rows (n+1)).real {v | paidAny bits t d v os} ≤
      os.length * total 45 d := by
  induction os with
  | nil => simp [paidAny]
  | cons o os ih =>
    refine (measureReal_union_le _ _).trans ((add_le_add ih (covered bits rows t d os o)).trans ?_)
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

variable {d : ℕ}
/-- A single whole-execution probability bound. Keep the rotation cost
as a real number until the final check, including when it is below 2⁻⁵⁰. -/
theorem joint (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) (b : ℝ)
    (hb : (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t os)) ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      Profile.start os.length + b + os.length * total 45 d := by
  have hh := (measureReal_union_le _ _).trans (add_le_add hb (paid_any bits rows t d os))
  rw [add_assoc]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (Radius.base_bound rows os) hh))
  exact fun v hv => or_iff_not_imp_left.mpr fun hu => or_iff_not_imp_left.mpr fun hp =>
    case_split bits t h₀ hd os v (Tilt.missed bits t h₀ os v hv) hu hp

theorem linked (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op)
    (h : Fiber.linked os) (hn : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      Profile.start os.length + os.length * (1/2^57) + os.length * total 45 d :=
  joint bits rows t h₀ hd os _ (Pivot.interrupted_bound bits rows t os h hn)
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
