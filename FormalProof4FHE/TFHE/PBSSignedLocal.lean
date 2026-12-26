module
public import FormalProof4FHE.TFHE.PBSSignedTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

variable (bits : Fin 1 → Bool) (rows : RowLaws stock) (t : Twiddles)

def transition (m : ℕ) (v : Batch 1) :=
  let okAt := fun d => Aggregate.good (secret v.1) t (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) (chain d) v.2.2 0
  okAt m ∧ ¬ okAt (m+1)

theorem secrets :
    (stockLaw rows 1).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
  have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows 1) := measurePreserving_fst.hasLaw
  rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
  exact secret_bound rows

theorem interrupted_chain (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (interrupted bits t (chain m))) ≤
      1/2^80 + 2^m/2^2543 := by
  have hh := interrupted_bound bits rows t _ (Fiber.self_linked m)
  simpa only [chain,List.length_replicate] using hh

theorem transition_bound (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (transition bits t m)) ≤
      1/2^44 + 1/2^630 + (1/2^80 + 2^(m+1)/2^2543) + 9*(1/2^45) := by
  have hk := (measureReal_union_le _ _).trans
    (add_le_add (secrets rows) (interrupted_chain bits rows t (m+1)))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hk (Stride.step_bound t bits rows m)))
  intro v hv
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨he,hc⟩ := not_or.mp hn
  exact ⟨he,Signed.paid _ _ _ _ _ m (not_not.mp hc) hv.1 hv.2⟩

theorem local48 (m : ℕ) (hm : m < 2502) :
    (stockLaw rows 1).real (Set.ofPred (transition bits t m)) ≤ 1/2^40 := by
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show m+1 ≤ 2502 by omega)
  refine (transition_bound bits rows t m).trans ?_
  linarith

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
