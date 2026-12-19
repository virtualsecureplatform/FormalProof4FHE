module
public import FormalProof4FHE.TFHE.PBSTiltStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Circuit
set_option exponentiation.threshold 8192
variable {n d k c f : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem renewal (hc : check d k c f) (m : ℕ)
    (h₀ : 1/2^44 + 1/2^630 + 1/2^80 + (2:ℝ)^m/2^2543 + (c:ℝ)/2^50 ≤ 1/2^40)
    (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length < m) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss d bits t os o)) ≤ 1/2^40 := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hu := FourStep.linked_local bits rows t (priced hc).1 os o h
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show (o::os).length ≤ m from hn)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hu).trans ?_))
  · exact fun _ hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩
  linarith only [hp,h₀]

theorem local65 (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length < 2502) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss 65 bits t os o)) ≤ 1/2^40 :=
  renewal bits rows t check65 2502 (by norm_num) os o h hn

theorem local66 (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length < 2500) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss 66 bits t os o)) ≤ 1/2^40 :=
  renewal bits rows t check66 2500 (by norm_num) os o h hn

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
