module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamCollision

@[expose] public section
/-! Full statement soundness with a short, independently sampled preparation tag. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSalt
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirLogSelection (chosen Trace record partition)
open WhirHonestStreamTag (Tag branch)
open WhirHonestStreamVerdict (loss bad risk)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamDomain (rename domain execution)
open WhirHonestStreamCollision (localBound total fee)
open WhirHonestStreamRouting (program)
open WhirHonestAdaptivePlan (value result)
open WhirLifetimeSearch (path member on_path)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request) (n : ℕ)

def failure (s : Tag n) := loss (program (rename (List.ofFn s) p) route)

private theorem cover (s : Tag n) : failure p route n s ⊆
    ⋃ t ∈ logs (record p), branch s t ∩ bad (route (chosen p t)) := by
  rintro w ⟨f,hit,no⟩
  let v := domain (List.ofFn s) w
  refine Set.mem_iUnion₂.mpr ⟨_,member p v,(on_path _ _ (member p v) v).mpr rfl,?_⟩
  rw [WhirLifetimeSearch.value]
  rw [program,result,(execution _ p w).1] at hit
  exact ⟨f,hit,no⟩

section
variable (weight : Tag n → ENNReal) (ρ : ENNReal) (maxAtom : ∀ s, weight s ≤ ρ)
include maxAtom

private theorem localSum (t : Trace) (r : Request) :
    ∑ s : Tag n, weight s * law (branch s t ∩ bad r) ≤
      ((∑ s, weight s) * (1 / 2^78) + ρ * 2^48) * law (cell t) := by
  rcases Set.eq_empty_or_nonempty (bad r) with eq|⟨v,hit⟩
  · simp [eq]
  have per (s : Tag n) : weight s * law (branch s t ∩ bad r) ≤
      (weight s * (1 / 2^78) + ρ * fee s r) * law (cell t) := by
    refine (mul_le_mul_of_nonneg_left (localBound s t r) zero_le).trans ?_
    rw [← mul_assoc,mul_add]
    exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (risk r) zero_le)
      (mul_le_mul_of_nonneg_right (maxAtom s) zero_le)) zero_le
  refine (Finset.sum_le_sum (fun s _ => per s)).trans ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (total r v hit) zero_le)) zero_le

theorem weighted : ∑ s : Tag n, weight s * law (failure p route n s) ≤
    (∑ s, weight s) * (1 / 2^78) + ρ * 2^48 := by
  refine (Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
    ((measure_mono (cover p route n s)).trans (measure_biUnion_finset_le _ _))
    (zero_le : (0 : ENNReal) ≤ weight s))).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun t _ =>
    localSum n weight ρ maxAtom t (route (chosen p t)))).trans ?_
  rw [← Finset.mul_sum,← partition,measure_univ,mul_one]

theorem distribution (norm : ∑ s, weight s = 1) :
    ∑ s : Tag n, weight s * law (failure p route n s) ≤ 1 / 2^78 + ρ * 2^48 := by
  simpa only [norm,one_mul] using weighted p route n weight ρ maxAtom
end

theorem sum : ∑ s : Tag n, law (failure p route n s) ≤
    (Fintype.card (Tag n) : ENNReal) * (1 / 2^78) + 2^48 := by
  simpa using weighted p route n (fun _ => 1) 1 (fun _ => le_rfl)

def mean := (∑ s : Tag n, law (failure p route n s)) / Fintype.card (Tag n)

theorem bound : mean p route n ≤ 1 / 2^78 + 2^48 / 256^n := by
  have size : (Fintype.card (Tag n) : ENNReal) = 256^n := by
    simp [Tag,Byte]
  refine (ENNReal.div_le_div_right (sum p route n) _).trans ?_
  rw [size,ENNReal.add_div,mul_div_assoc,
    ENNReal.mul_div_cancel (by positivity) (by finiteness)]

theorem short : mean p route 16 ≤ 1 / 2^78 + 1 / 2^80 := by
  refine (bound p route 16).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem standard : mean p route 22 ≤ 1 / 2^78 + 1 / 2^128 := by
  refine (bound p route 22).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem existsTag :
    ∃ s : Tag n, law (failure p route n s) ≤ 1 / 2^78 + 2^48 / 256^n := by
  obtain ⟨s,_,h⟩ := Finset.exists_min_image Finset.univ
    (fun t => law (failure p route n t)) Finset.univ_nonempty
  refine ⟨s,le_trans ?_ (bound p route n)⟩
  have small := Finset.sum_le_sum h
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at small
  unfold mean
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),mul_comm]
  exact small

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSalt
