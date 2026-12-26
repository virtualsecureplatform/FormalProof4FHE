module
public import FormalProof4FHE.TFHE.PBSFineProgram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

open Circuit
set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem inactive :
    (stockLaw rows n).real {v | ¬ ActiveKey (secret v.1)} ≤ 1/2^630 := by
  have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows n) := measurePreserving_fst.hasLaw
  rw [he.measureReal_eq (p := fun k => ¬ActiveKey (secret k)) ((Set.to_countable _).measurableSet)]
  have hu : MeasurePreserving (fun u : Random => u.1.1) (uniform Random) (uniform Secret) := by
    rw [uniform_prod (α := Fixed),uniform_prod (α := Secret)]
    exact measurePreserving_fst.comp measurePreserving_fst
  have : IsProbabilityMeasure (pairNoise rows) := by unfold pairNoise; infer_instance
  have hp : HasLaw (fun u : Triple.Sample => u.1.1.1) (uniform Secret) (Triple.law rows) :=
    (hu.comp measurePreserving_fst).hasLaw
  rw [← hp.measureReal_eq (p := fun k => ¬ActiveKey (secret k)) ((Set.to_countable _).measurableSet)]
  exact zero_bound rows

theorem estimate (os : List Op) (o : Op) (h : Branch.fits n os (ordered o)) :
    (stockLaw rows (n+1)).real (Set.ofPred (excess bits t os o)) ≤
      1/2^630 + 3 * Branch.budget (max 1 os.length) + 1/2^62 := by
  have hu := (measureReal_union_le _ _).trans (add_le_add
    (inactive (n := n+1) rows) (Branch.triple bits rows t os _ (FourStep.sorted o) h))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hu (checked bits rows t os o)))
  intro v hv
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨ha,ho⟩ := not_or.mp hn
  exact ⟨not_not.mp ha,not_not.mp fun he => ho (Branch.needs bits t os o v he),hv⟩

theorem stock_bound (os : List Op) (o : Op) (h : Branch.fits n os (ordered o))
    (hn : os.length ≤ 2479) :
    (stockLaw rows (n+1)).real (Set.ofPred (excess bits t os o)) ≤ 1/2^61 := by
  refine (estimate bits rows t os o h).trans ?_
  have hh := Branch.budget_le (show max 1 os.length ≤ 2479 by omega)
  unfold Branch.budget at hh ⊢
  linarith

theorem linked (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length ≤ 2479) :
    (stockLaw rows (n+1)).real (Set.ofPred (excess bits t os o)) ≤ 1/2^61 :=
  stock_bound bits rows t os o
    (Branch.fits_start os o (Branch.of_linked n _ h) (by omega)) hn

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
