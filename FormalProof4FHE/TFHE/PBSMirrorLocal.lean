module
public import FormalProof4FHE.TFHE.PBSMirrorOrdinary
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
set_option exponentiation.threshold 1024
open Coupled (fault)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem drop_exception (os : List Op) (o : Op) {b : ℝ}
    (h : (stockLaw rows (n+1)).real {v | ¬exceptional v.1 ∧ fault 66 bits t os o v} ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 66 bits t os o)) ≤
      1/2^44 + 1/2^630 + b := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hk h))
  exact fun v hv => or_iff_not_imp_left.mpr fun h => ⟨h,hv⟩

theorem local66 (os : List Op) (o : Op) (h : (Cone.distinct n (o::os)).length ≤ 595) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 66 bits t os o)) ≤ 1/2^40 := by
  refine (drop_exception bits rows t os o (ordinary bits rows t os o)).trans ?_
  have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h
  norm_num at ht ⊢
  linarith only [ht]

theorem cone66 (os : List Op) (o : Op)
    (h : (Cone.distinct n (Cone.schedule n os o)).length ≤ 595) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 66 bits t os o)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => (Coupled.cone_eq 66 bits t os o v).mpr hv).trans
    (local66 bits rows t _ _ h)

theorem linked_local66 (os : List Op) (o : Op) (h : Fiber.linked (o::os))
    (hn : (o::os).length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 66 bits t os o)) ≤ 1/2^40 := by
  have hr := (Pivot.interrupted_bound bits rows t _ h hn).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) (by positivity))
  have hh := (measureReal_union_le _ _).trans
    (add_le_add hr ((incident bits rows t 66 os o (by decide) use42).trans strong66))
  refine (drop_exception bits rows t os o ((measureReal_mono ?_).trans hh)).trans (by norm_num)
  exact fun v hv => or_iff_not_imp_left.mpr fun hb => ⟨hv.1,seen bits t _ _ _ v hv.2 hb⟩
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
