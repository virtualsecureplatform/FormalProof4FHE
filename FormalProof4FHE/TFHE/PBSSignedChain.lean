module
public import FormalProof4FHE.TFHE.PBSSignedLocal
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

theorem first (m : ℕ) (v : Batch 1) (hi : ¬ Aggregate.wideInput v.2.1)
    (h : Aggregate.failed48 t bits (chain m) v) : ∃ j < m, transition bits t j v := by
  induction m with
  | zero =>
    obtain ⟨j,hj⟩ := h
    exact False.elim (hj (Aggregate.input48_ok bits _ _ hi j))
  | succ m ih =>
    by_cases hh : Aggregate.failed48 t bits (chain m) v
    · obtain ⟨j,hj,hp⟩ := ih hh
      exact ⟨j,by omega,hp⟩
    refine ⟨m,by omega,not_not.mp (fun hn => hh ⟨0,hn⟩),?_⟩
    obtain ⟨i,hf⟩ := h
    cases i with
    | zero => exact hf
    | succ i =>
      rw [chain_step] at hf
      exact False.elim (hh ⟨i,hf⟩)

def incident (m : ℕ) (v : Batch 1) :=
  (exceptional v.1 ∨ Aggregate.wideInput v.2.1) ∨ interrupted bits t (chain m) v

theorem case_split (m : ℕ) (v : Batch 1) (h : Aggregate.failed48 t bits (chain m) v) :
    incident bits t m v ∨ ∃ j : Fin m, Stride.chargedStep t bits j.val v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨hb,hc⟩ := not_or.mp hn
  obtain ⟨hk,hi⟩ := not_or.mp hb
  obtain ⟨j,hj,hf⟩ := first bits t m v hi h
  exact ⟨⟨j,hj⟩,hk,Signed.paid _ _ _ _ _ j
    (earlier_clear _ _ _ _ m (j+1) (not_not.mp hc) hj) hf.1 hf.2⟩

theorem incident_bound (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (incident bits t m)) ≤
      1/2^44 + 1/2^630 + 1/2^80 + (1/2^80 + 2^m/2^2543) := by
  have hi : (stockLaw rows 1).real {w | Aggregate.wideInput w.2.1} ≤ 1/2^80 := by
    have h : HasLaw (fun w : Batch 1 => w.2.1) (inputLaw rows 1) (stockLaw rows 1) :=
      (measurePreserving_fst.comp measurePreserving_snd).hasLaw
    rw [h.measureReal_eq (p := Aggregate.wideInput) ((Set.to_countable _).measurableSet)]
    simpa using Aggregate.wideInput_bound rows 1
  have hb := (measureReal_union_le _ _).trans (add_le_add (secrets rows) hi)
  exact (measureReal_union_le _ _).trans (add_le_add hb (interrupted_chain bits rows t m))

theorem chain_bound (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain m))) ≤
      1/2^44 + 1/2^630 + 1/2^79 + 2^m/2^2543 + (m:ℝ)*(9/2^45) := by
  let A := fun j : Fin m => Set.ofPred (Stride.chargedStep t bits j.val)
  have hh := (measureReal_iUnion_fintype_le A).trans
    (Finset.sum_le_sum (fun j _ => Stride.step_bound t bits rows j.val))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (incident_bound bits rows t m) hh).trans ?_))
  · exact fun v hv => (case_split bits t m v hv).imp_right fun h => Set.mem_iUnion.mpr h
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
