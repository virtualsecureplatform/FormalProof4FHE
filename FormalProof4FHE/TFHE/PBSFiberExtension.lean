module
public import FormalProof4FHE.TFHE.PBSFiberChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant
open Stride
set_option maxRecDepth 4096
section
variable (s : Setup stock) (t : Twiddles) (w : Sample) (p : ℕ → Bool) (f : ℕ → Cipher)
theorem split847 (d : ℕ) (h : Aggregate.failure48 s t p f (chain (d+847)) w) :
    Aggregate.failure48 s t p f (chain 847) w ∨
      ∃ j < d, nextPaid s t w p f (j+847) ∨ unpaid s t w p f (j+847) := by
  induction d with
  | zero => exact Or.inl h
  | succ d ih =>
    by_cases ht : Aggregate.failure48 s t p f (chain (d+847)) w
    · rcases ih ht with hh|⟨j,hj,h⟩
      · exact Or.inl hh
      exact Or.inr ⟨j,by omega,h⟩
    exact Or.inr ⟨d,by omega,step_split s t w p f (d+847) ht h⟩


end

variable (t : Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock)

def prefixEvent (v : Batch 1) :=
  (exceptional v.1 ∨ Aggregate.wideInput v.2.1) ∨
    Aggregate.accounted48 t bits (chain 847) v ∨ broke bits t (chain 847) v

theorem prefixEvent_bound :
    (stockLaw rows 1).real (Set.ofPred (prefixEvent t bits)) ≤ 28016/2^50 := by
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
    (Aggregate.accounted48_bound rows t bits (chain 847)) (rank_bound bits rows t (chain 847) (self_linked _) (by rw [chain,List.length_replicate])))
  refine (measureReal_union_le _ _).trans ((add_le_add hu hv).trans ?_)
  rw [chain,List.length_replicate]
  norm_num


def later847 (d : ℕ) (v : Batch 1) :=
  ¬ prefixEvent t bits v ∧ ∃ j < d, unpaid (secret v.1) t v.2.2 (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) (j+847)

/-- Fixed chain, arbitrary depth. The remaining event starts at gate
848 and requires distinct labeled codes and failure of the step-four
test at the first failing gate. -/
theorem after847 (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain (d+847)))) ≤
      (28016 + 288*(d:ℝ))/2^50 +
      (stockLaw rows 1).real (Set.ofPred (later847 t bits d)) := by
  let A := fun j : Fin d => Set.ofPred (chargedStep t bits (j.val+847))
  have hh := (measureReal_iUnion_fintype_le A).trans
    (Finset.sum_le_sum (fun j _ => Stride.step_bound t bits rows (j.val+847)))
  have hb := (measureReal_union_le _ _).trans (add_le_add (prefixEvent_bound t bits rows) hh)
  have hc : (stockLaw rows 1).real (Set.ofPred (prefixEvent t bits) ∪ ⋃ j, A j) ≤
      (28016 + 288*(d:ℝ))/2^50 := by
    refine hb.trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hc (le_refl _)))
  intro v h
  by_cases he : prefixEvent t bits v
  · exact Or.inl (Or.inl he)
  obtain ⟨⟨hk,hi⟩,hs,ht⟩ := (show (¬exceptional v.1 ∧ ¬Aggregate.wideInput v.2.1) ∧
    ¬Aggregate.accounted48 t bits (chain 847) v ∧ ¬broke bits t (chain 847) v from
    ⟨not_or.mp (not_or.mp he).1,not_or.mp (not_or.mp he).2⟩)
  rcases split847 (secret v.1) t v.2.2 (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) d h with hp|⟨j,hj,hp|hp⟩
  · rcases Aggregate.partition _ t _ _ (Aggregate.input48_ok bits v.1 v.2.1 hi) _ _ hp with h|h
    · exact False.elim (hs ⟨hk,h⟩)
    exact False.elim (ht (residual_broke bits t (chain 847) v ⟨hk,hi,h⟩))
  · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hk,hp⟩))
  exact Or.inr ⟨he,j,hj,hp⟩

theorem sufficient847 (d : ℕ)
    (h : (stockLaw rows 1).real (Set.ofPred (later847 t bits d)) ≤
      (839312 + 736*(d:ℝ))/2^50) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain (d+847)))) ≤
      (d+847:ℝ)/2^40 := by
  refine (after847 t bits rows d).trans ((add_le_add le_rfl h).trans ?_)
  exact le_of_eq (by ring)


end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
