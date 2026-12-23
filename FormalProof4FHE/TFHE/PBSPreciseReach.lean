module
public import FormalProof4FHE.TFHE.PBSPreciseCone
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Coupled (fault)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def supported (n : ℕ) (os : List Op) (o : Op) :=
  fits n os o ∨ fits n (Cone.code n os o) (Cone.root n os o)

instance decFits (n : ℕ) (os : List Op) (o : Op) : Decidable (fits n os o) := by
  unfold fits
  infer_instance

instance decSupported (n : ℕ) (os : List Op) (o : Op) : Decidable (supported n os o) := by
  unfold supported
  infer_instance

def cones (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => cones n os ∧ supported n os o

instance decCones (n : ℕ) (os : List Op) : Decidable (cones n os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [cones]
    exact instDecidableAnd

def incidentAny (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => incidentAny v os ∨ fault 72 bits t os o v

theorem ancestors (os : List Op) (h : cones n os) :
    (stockLaw rows (n+1)).real {v | incidentAny bits t v os} ≤
      os.length * (938/2^50) := by
  induction os with
  | nil => simp [incidentAny]
  | cons o os ih =>
    have hh := h.2.elim (fit72 bits rows t os o) (cone72 bits rows t os o)
    refine (measureReal_union_le _ _).trans ((add_le_add (ih h.1) hh).trans ?_)
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem locate (v : Batch (n+1)) (os : List Op) (hi : Radius.safeInputs v os)
    (h : Radius.missed bits t 72 v os) : incidentAny bits t v os := by
  induction os with
  | nil => exact False.elim h
  | cons o os ih =>
    exact or_iff_not_imp_left.mpr fun hh =>
      Radius.first bits t (by decide) (by decide) v os o (fun he => hh (ih hi.1 he)) h hi

/-- The overall number of wires is unrestricted. -/
theorem each (os : List Op) (h : cones n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^40) := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (Radius.input_bound rows os) (ancestors bits rows t os h)).trans ?_))
  · exact fun v hv => or_iff_not_imp_left.mpr fun hi =>
      locate bits t v os (not_not.mp hi) (Tilt.missed bits t (by decide) os v hv)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
