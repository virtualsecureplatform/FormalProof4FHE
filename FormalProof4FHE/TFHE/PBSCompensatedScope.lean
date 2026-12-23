module
public import FormalProof4FHE.TFHE.PBSCompensatedChosen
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
open Coupled (fault)
set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def incidentAny (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => incidentAny v os ∨ fault 86 bits t os o v

theorem locate (v : Batch (n+1)) (os : List Op) (hi : Radius.safeInputs v os)
    (h : Radius.missed bits t 86 v os) : incidentAny bits t v os := by
  induction os with
  | nil => exact False.elim h
  | cons o os ih =>
    exact or_iff_not_imp_left.mpr fun hh =>
      Radius.first bits t (by decide) (by decide) v os o (fun he => hh (ih hi.1 he)) h hi

theorem cone (os : List Op) (o : Op) (h : Slope.coneTest n os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 86 bits t os o)) ≤ 925/2^50 :=
  (measureReal_mono fun v hv => (Coupled.cone_eq 86 bits t os o v).mpr hv).trans
    (local86 bits rows t _ _ h)

theorem ancestors (os : List Op) (h : Slope.fits n os) :
    (stockLaw rows (n+1)).real {v | incidentAny bits t v os} ≤
      os.length * (925/2^50) := by
  induction os with
  | nil => simp [incidentAny]
  | cons o os ih =>
    refine (measureReal_union_le _ _).trans
      ((add_le_add (ih h.1) (cone bits rows t os o h.2)).trans ?_)
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem each (os : List Op) (h : Slope.fits n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤
      os.length * (1/2^40) := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (Radius.input_bound rows os) (ancestors bits rows t os h)).trans ?_))
  · exact fun v hv => or_iff_not_imp_left.mpr fun hi =>
      locate bits t v os (not_not.mp hi) (Tilt.missed bits t (by decide) os v hv)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem each1356 (os : List Op) (h : ∀ p o q, os = p ++ o::q →
    (Cone.distinct n (Cone.schedule n q o)).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤
      os.length * (1/2^40) := by
  apply each bits rows t os
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨ih (fun p a q he => h (o::p) a q (by simp [he])), ?_⟩
    exact h [] o os rfl
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
