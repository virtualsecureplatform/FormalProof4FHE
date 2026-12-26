module
public import FormalProof4FHE.TFHE.PBSChronologyRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
set_option exponentiation.threshold 1024

theorem local_bound (hr : Coupled.Rate d c) (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Coupled.fault d bits t os o)) ≤
      1/2^44 + 1/2^630 + ((2^(Cone.distinct n (o::os)).length-1)/2^637 + (c:ℝ)/2^50) := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hk (ordinary bits rows t hr os o)))
  exact fun v hv => or_iff_not_imp_left.mpr fun h => ⟨h,hv⟩

theorem local66 (os : List Op) (o : Op) (h : (Cone.distinct n (o::os)).length ≤ 594) :
    (stockLaw rows (n+1)).real (Set.ofPred (Coupled.fault 66 bits t os o)) ≤ 1/2^40 := by
  refine (local_bound bits rows t (Tilt.priced Tilt.check66).2 os o).trans ?_
  have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h
  norm_num at ht ⊢
  linarith only [ht]

theorem cone66 (os : List Op) (o : Op)
    (h : (Cone.distinct n (Cone.schedule n os o)).length ≤ 594) :
    (stockLaw rows (n+1)).real (Set.ofPred (Coupled.fault 66 bits t os o)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => (Coupled.cone_eq 66 bits t os o v).mpr hv).trans
    (local66 bits rows t _ _ h)
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
