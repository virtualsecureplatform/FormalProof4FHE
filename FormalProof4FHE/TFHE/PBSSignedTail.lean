module
public import FormalProof4FHE.TFHE.PBSSignedBudget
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

/-- The only remaining case is a first failure beyond the chosen cutoff,
on a new labeled code and with the actual stride test failing. -/
def unpaidAt (j : ℕ) (v : Batch 1) :=
  Stride.unpaid (secret v.1) t v.2.2 (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) j

def remainder (k m : ℕ) (v : Batch 1) :=
  ¬ incident bits t k v ∧ (∀ j < m, ¬ Stride.chargedStep t bits j v) ∧
    ∃ j < m, k ≤ j ∧ unpaidAt bits t j v

theorem at_first (m : ℕ) (v : Batch 1) (hk : ¬ exceptional v.1)
    (hi : ¬ Aggregate.wideInput v.2.1) (h : Aggregate.failed48 t bits (chain m) v)
    (hp : ∀ j < m, ¬ Stride.chargedStep t bits j v) :
    ∃ j < m, unpaidAt bits t j v := by
  induction m with
  | zero =>
    obtain ⟨i,hn⟩ := h
    exact False.elim (hn (Aggregate.input48_ok bits _ _ hi i))
  | succ m ih =>
    by_cases hh : Aggregate.failed48 t bits (chain m) v
    · obtain ⟨j,hj,hf⟩ := ih hh (fun j hj => hp j (by omega))
      exact ⟨j,by omega,hf⟩
    exact ⟨m,by omega,(Stride.step_split _ _ _ _ _ m hh h).resolve_left
      (fun he => hp m (by omega) ⟨hk,he⟩)⟩

theorem tail_split (k m : ℕ) (v : Batch 1) (h : Aggregate.failed48 t bits (chain m) v) :
    (incident bits t k v ∨ ∃ j : Fin m, Stride.chargedStep t bits j.val v) ∨
      remainder bits t k m v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨hb,hp⟩ := not_or.mp hn
  have hs : ∀ j < m, ¬ Stride.chargedStep t bits j v :=
    fun j hj h => hp ⟨⟨j,hj⟩,h⟩
  obtain ⟨hk,hi⟩ := not_or.mp (not_or.mp hb).1
  obtain ⟨j,hj,hu⟩ := at_first bits t m v hk hi h hs
  refine ⟨hb,hs,j,hj,le_of_not_gt fun he => ?_,hu⟩
  exact hu.2.2.1 (self_test _ _ _ _ _ j (earlier_clear _ _ _ _ k (j+1)
    (not_not.mp (not_or.mp hb).2) he))

theorem any_depth (k m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain m))) ≤
      (1/2^44 + 1/2^630 + 1/2^79 + 2^k/2^2543 + (m:ℝ)*(9/2^45)) +
      (stockLaw rows 1).real (Set.ofPred (remainder bits t k m)) := by
  let A := fun j : Fin m => Set.ofPred (Stride.chargedStep t bits j.val)
  have hh := (measureReal_iUnion_fintype_le A).trans
    (Finset.sum_le_sum (fun j _ => Stride.step_bound t bits rows j.val))
  have hp := (measureReal_union_le _ _).trans (add_le_add (incident_bound bits rows t k) hh)
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (hp.trans ?_) le_rfl))
  · exact fun v hv => (tail_split bits t k m v hv).imp_left fun h =>
      h.imp_right fun ha => Set.mem_iUnion.mpr ha
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
