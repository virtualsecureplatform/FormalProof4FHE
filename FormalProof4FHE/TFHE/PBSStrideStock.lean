module
public import FormalProof4FHE.TFHE.PBSStrideChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant

open Circuit Circuit.Four
variable (t : Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock)

def initial (v : Batch 1) :=
  (exceptional v.1 ∨ Aggregate.wideInput v.2.1) ∨
    Aggregate.accounted48 t bits (chain 4) v ∨ unavailable t bits v

theorem initial_bound :
    (stockLaw rows 1).real (Set.ofPred (initial t bits)) ≤ 4995/2^54 := by
  let μ := stockLaw rows 1
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have h : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [h.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hi : μ.real {w | Aggregate.wideInput w.2.1} ≤ (1:ℕ) * (1/2^80) := by
    have h : HasLaw (fun w : Batch 1 => w.2.1) (inputLaw rows 1) μ :=
      (measurePreserving_fst.comp measurePreserving_snd).hasLaw
    rw [h.measureReal_eq (p := Aggregate.wideInput) ((Set.to_countable _).measurableSet)]
    exact Aggregate.wideInput_bound rows _
  have ha : (1:ℝ)/2^630 ≤ 1/2^80 := by gcongr <;> norm_num
  have hu := (measureReal_union_le _ _).trans (add_le_add
    (hk.trans (add_le_add le_rfl ha)) hi)
  have hv := (measureReal_union_le _ _).trans (add_le_add
    (Aggregate.accounted48_bound rows t bits (chain 4)) (unavailable_bound t bits rows))
  refine (measureReal_union_le _ _).trans ((add_le_add hu hv).trans ?_)
  rw [chain,List.length_replicate]
  norm_num

def chargedStep (m : ℕ) (v : Batch 1) :=
  ¬exceptional v.1 ∧ nextPaid (secret v.1) t v.2.2 (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) m

theorem step_bound (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (chargedStep t bits m)) ≤ 9*(1/2^45) := by
  refine Aggregate.mixture _ (fun v : Batch 1 =>
    nextPaid (secret v.1) t v.2.2 (Shared.Circuit.source bits)
      (Circuit.inputs bits v.1 v.2.1) m) (by norm_num) ?_
  intro k hk c hc hd hl
  apply Gates.average _ _ (mul_nonneg (by norm_num) (Aggregate.positive_cost c))
  intro x
  exact local_bound (secret k) t (tree (Circuit.inputs bits k x) (chain m) 0)
    (logic (Shared.Circuit.source bits) (chain m) 0) c rows hc hd hl
    (not_not.mp (not_or.mp hk).1) (not_not.mp (not_or.mp hk).2)

def outstanding (d : ℕ) (v : Batch 1) :=
  ¬ initial t bits v ∧ ∃ j < d, unpaid (secret v.1) t v.2.2 (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) (j+4)

/-- Fixed chain, arbitrary depth. The remaining event starts at gate
five and requires distinct labeled codes and failure of the step-four
test at the first failing gate. -/
theorem extension (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain (d+4)))) ≤
      (4995 + 4608*(d:ℝ))/2^54 +
      (stockLaw rows 1).real (Set.ofPred (outstanding t bits d)) := by
  let A := fun j : Fin d => Set.ofPred (chargedStep t bits (j.val+4))
  have hh := (measureReal_iUnion_fintype_le A).trans
    (Finset.sum_le_sum (fun j _ => step_bound t bits rows (j.val+4)))
  have hb := (measureReal_union_le _ _).trans (add_le_add (initial_bound t bits rows) hh)
  have hc : (stockLaw rows 1).real (Set.ofPred (initial t bits) ∪ ⋃ j, A j) ≤
      (4995 + 4608*(d:ℝ))/2^54 := by
    refine hb.trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hc (le_refl _)))
  intro v h
  by_cases he : initial t bits v
  · exact Or.inl (Or.inl he)
  obtain ⟨⟨hk,hi⟩,hs,ht⟩ := (show (¬exceptional v.1 ∧ ¬Aggregate.wideInput v.2.1) ∧
    ¬Aggregate.accounted48 t bits (chain 4) v ∧ ¬unavailable t bits v from
    ⟨not_or.mp (not_or.mp he).1,not_or.mp (not_or.mp he).2⟩)
  rcases split (secret v.1) t v.2.2 (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) d h with hp|⟨j,hj,hp|hp⟩
  · rcases Aggregate.partition _ t _ _ (Aggregate.input48_ok bits v.1 v.2.1 hi) _ _ hp with h|h
    · exact False.elim (hs ⟨hk,h⟩)
    exact False.elim (ht (Aggregate.prefix_residual t bits v 4 le_rfl ⟨hk,hi,h⟩))
  · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hk,hp⟩))
  exact Or.inr ⟨he,j,hj,hp⟩

theorem sufficient (d : ℕ)
    (h : (stockLaw rows 1).real (Set.ofPred (outstanding t bits d)) ≤
      (60541 + 11776*(d:ℝ))/2^54) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain (d+4)))) ≤
      (d+4:ℝ)/2^40 := by
  refine (extension t bits rows d).trans ((add_le_add le_rfl h).trans ?_)
  exact le_of_eq (by ring)

end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
