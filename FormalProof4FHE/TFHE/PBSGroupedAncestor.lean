module
public import FormalProof4FHE.TFHE.PBSGroupedLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Coupled (fault)
set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def coneTest (n : ℕ) (os : List Op) (o : Op) :=
  (Cone.distinct n (Cone.schedule n os o)).length ≤ 960

def fits (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => fits n os ∧ coneTest n os o

instance decFits (n : ℕ) (os : List Op) : Decidable (fits n os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [fits,coneTest]
    exact instDecidableAnd

theorem cone (os : List Op) (o : Op) (h : coneTest n os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 72 bits t os o)) ≤ 433/2^50 :=
  (measureReal_mono fun v hv => (Coupled.cone_eq 72 bits t os o v).mpr hv).trans
    (local72 bits rows t _ _ h)

theorem ancestors (os : List Op) (h : fits n os) :
    (stockLaw rows (n+1)).real {v | Precise.incidentAny bits t v os} ≤
      os.length * (433/2^50) := by
  induction os with
  | nil => simp [Precise.incidentAny]
  | cons o os ih =>
    refine (measureReal_union_le _ _).trans
      ((add_le_add (ih h.1) (cone bits rows t os o h.2)).trans ?_)
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem each (os : List Op) (h : fits n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^41) := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (Radius.input_bound rows os) (ancestors bits rows t os h)).trans ?_))
  · exact fun v hv => or_iff_not_imp_left.mpr fun hi =>
      Precise.locate bits t v os (not_not.mp hi) (Tilt.missed bits t (by decide) os v hv)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
