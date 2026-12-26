module
public import FormalProof4FHE.TFHE.PBSBranchAccept
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

open Circuit.Radius (missed base outputFailure)

theorem local55 (os : List Op) (o : Op) (h : score n os o < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss 55 bits t os o)) ≤ 1/2^40 := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hh := scored bits rows t os o h
  have hl : (score n os o:ℝ) ≤ 931 := by exact_mod_cast admitted os o h
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hh).trans ?_))
  · exact fun v hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩
  linarith

theorem price_le (n : ℕ) (os : List Op) :
    price (score n) os ≤ 1/2^44 + 1/2^630 + os.length * (1/2^79) +
      os.length * (931/2^50) := by
  have hu : total (score n) os ≤ os.length * 931 := by
    induction os with
    | nil => exact le_rfl
    | cons o os ih =>
      rw [total,List.length_cons,Nat.succ_mul]
      apply Nat.add_le_add ih
      rw [charge]
      split
      next hh => exact admitted os o hh
      decide
  have hc : (total (score n) os:ℝ) ≤ (os.length:ℝ) * 931 := by exact_mod_cast hu
  rw [price]
  linarith

theorem arbitrary55 (os : List Op) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤
      price (score n) os +
        (stockLaw rows (n+1)).real (Set.ofPred (residual bits t (score n) os)) :=
  arbitrary bits rows t _ scored os

theorem used55 (os : List Op) (h : accepts n os) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ os.length * (1/2^40) := by
  cases os with
  | nil => simp [Radius.missed]
  | cons o os =>
    have hl : (1:ℝ) ≤ (o::os).length := by simp
    refine (certified bits rows t _ scored 4095 (by decide) _ h).trans
      ((price_le _ _).trans ?_)
    linarith

theorem outputs (os : List Op) (h : accepts n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤
      os.length * (1/2^40) :=
  (measureReal_mono fun v hv => Radius.output_missed bits t _ v hv).trans
    (used55 bits rows t os h)

theorem share (os : List Op) (h : accepts n (Cone.distinct n os)) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  (measureReal_mono fun v hv => Radius.compact bits t v os hv).trans
    (outputs bits rows t _ h)

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
