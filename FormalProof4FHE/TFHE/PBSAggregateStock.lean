module
public import FormalProof4FHE.TFHE.PBSAggregateCircuit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

open Circuit
variable (rows : RowLaws stock)

def large48 (w : Word) := ¬ Within w.val 0 (1/48)

theorem fresh48 : (operand rows).real (Set.ofPred large48) ≤ 1/2^80 := by
  have hl : HasLaw (toWord 32) (operand rows) rows.br.measure :=
    ⟨(toWord_measurable _).aemeasurable,rfl⟩
  rw [← hl.measureReal_eq (p := large48) ((Set.to_countable _).measurableSet)]
  have ht : fits 79 (1/8-1/48) (stock.bkSD^2) = true := by decide +kernel
  have hv : (sqProxy (stock.bkSD:ℝ) : ℝ) = ((stock.bkSD^2:ℚ):ℝ) := by
    rw [Rat.cast_pow]; rfl
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (oneSide ht hv rows.br.estimate) (oneSide ht hv rows.br.estimate.neg)).trans
      (by norm_num)))
  intro x hx
  refine le_abs.mp (show 1/8 - ((1/8-1/48:ℚ):ℝ) ≤ |quantize 32 x| from ?_)
  by_contra! h
  push_cast at h
  obtain ⟨k,hk⟩ := sampleWord_phase 32 x
  apply hx
  refine ⟨sampleWord 32 x + 2^32*k,?_,?_⟩
  · rw [word_value,zero_add]
    exact Int.modEq_iff_add_fac.mpr ⟨k,rfl⟩
  · push_cast
    rw [show ((sampleWord 32 x:ℝ)+4294967296*k)/2^32 = quantize 32 x by rw [hk]; ring]
    linarith

variable {n : ℕ}
def wideInput (m : Inputs n) := ∃ i, large48 (m.2 i)

theorem wideInput_bound (n : ℕ) :
    (inputLaw rows n).real (Set.ofPred wideInput) ≤ n * (1/2^80) := by
  let A (i : Fin n) := {m : Inputs n | large48 (m.2 i)}
  have hi (i) : (inputLaw rows n).real (A i) ≤ 1/2^80 := by
    have hl : HasLaw (fun m : Inputs n => (m.2 i)) (operand rows) (inputLaw rows n) :=
      ((measurePreserving_eval (fun _ : Fin n => operand rows) i).comp measurePreserving_snd).hasLaw
    unfold A
    rw [hl.measureReal_eq (p := large48) ((Set.to_countable _).measurableSet)]
    exact fresh48 rows
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun i _ => hi i)).trans (by simp)))
  exact fun _ h => Set.mem_iUnion.mpr h

variable (t : Twiddles) (bits : Fin (n+1) → Bool) (os : List Op)
theorem input48_ok (k : Secret) (m : Inputs (n+1)) (hm : ¬ wideInput m) (i : ℕ) :
    close (secret k) 48 (Circuit.inputs bits k m i) (Shared.Circuit.source bits i) := by
  let j := Fin.ofNat (n+1) i
  obtain ⟨e,h₁,h₂⟩ := not_not.mp (show ¬ large48 (m.2 j) from fun h => hm ⟨j,h⟩)
  rw [zero_add] at h₁
  have he : Native.phase (secret k) (Circuit.inputs bits k m i) ≡
      encodeWord (Shared.Circuit.source bits i) + (m.2 j).val [ZMOD 2^32] :=
    encrypt_phase _ _ _ _
  exact ⟨e,he.trans (h₁.add_left _),by simpa using h₂⟩

def failed48 (w : Batch (n+1)) :=
  failure48 (secret w.1) t (Shared.Circuit.source bits) (Circuit.inputs bits w.1 w.2.1) os w.2.2

def residual48 (w : Batch (n+1)) :=
  ¬ exceptional w.1 ∧ ¬ wideInput w.2.1 ∧
    untested (secret w.1) t (Shared.Circuit.source bits) (Circuit.inputs bits w.1 w.2.1) os w.2.2

def accounted48 (w : Batch (n+1)) :=
  ¬ exceptional w.1 ∧
    covered (secret w.1) t (Shared.Circuit.source bits) (Circuit.inputs bits w.1 w.2.1) os w.2.2

theorem accounted48_bound :
    (stockLaw rows (n+1)).real (Set.ofPred (accounted48 t bits os)) ≤ os.length * (1/2^45) := by
  refine mixture _ (fun w : Batch (n+1) =>
    covered (secret w.1) t (Shared.Circuit.source bits) (Circuit.inputs bits w.1 w.2.1) os w.2.2)
    (by positivity) ?_
  intro k hk c hc hd hl
  apply Gates.average _ _ (mul_nonneg (by positivity) (positive_cost c))
  intro m
  exact covered_bound (secret k) t (Shared.Circuit.source bits) (Circuit.inputs bits k m) rows c hc hd hl
    (not_not.mp (not_or.mp hk).1) (not_not.mp (not_or.mp hk).2) os

theorem circuit48 :
    (stockLaw rows (n+1)).real (Set.ofPred (failed48 t bits os)) ≤
      (1/2^44 + 1/2^630 + (n+1:ℕ) * (1/2^80) + os.length * (1/2^45)) +
      (stockLaw rows (n+1)).real (Set.ofPred (residual48 t bits os)) := by
  let μ := stockLaw rows (n+1)
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have h : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [h.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hi : μ.real {w | wideInput w.2.1} ≤ (n+1:ℕ) * (1/2^80) := by
    have h : HasLaw (fun w : Batch (n+1) => w.2.1) (inputLaw rows (n+1)) μ :=
      (measurePreserving_fst.comp measurePreserving_snd).hasLaw
    rw [h.measureReal_eq (p := wideInput) ((Set.to_countable _).measurableSet)]
    exact wideInput_bound rows _
  have hu := (measureReal_union_le _ _).trans (add_le_add hk hi)
  have hc := (measureReal_union_le _ _).trans (add_le_add hu (accounted48_bound rows t bits os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hc (le_refl _)))
  intro w hw
  by_cases he : exceptional w.1
  · exact Or.inl (Or.inl (Or.inl he))
  by_cases hl : wideInput w.2.1
  · exact Or.inl (Or.inl (Or.inr hl))
  rcases partition _ t _ _ (input48_ok bits w.1 w.2.1 hl) os w.2.2 hw with h|h
  · exact Or.inl (Or.inr ⟨he,h⟩)
  exact Or.inr ⟨he,hl,h⟩


end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
